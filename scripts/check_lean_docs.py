#!/usr/bin/env python3

from pathlib import Path
import argparse
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

from markdown_it import MarkdownIt


ROOT = Path(__file__).resolve().parents[1]
MARKDOWN = MarkdownIt("commonmark").enable("table")
LEAN_DOC = re.compile(r"(?:lean|formalization)", re.IGNORECASE)
BACKSLASH_MATH = re.compile(r"(?<!\\)\\[][()]")
DOLLAR_DISPLAY = re.compile(r"\$\$")
RUN_IN_MATH_FENCE = re.compile(r"(?m)^\s*```[^`\r\n]+```math\s*$")
CONTROL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f]")
CONTROL_REPAIRS = {"\x07": "\\a", "\x08": "\\b", "\x0b": "\\v", "\x0c": "\\f"}
INLINE_FORMS = re.compile(
    r"\$(`+)(?!`)(.*?)(?<!`)\1(?!`)\$"
    r"|(`+)(?!`).*?(?<!`)\3(?!`)"
    r"|(?<!\\)\\\((.+?)(?<!\\)\\\)"
    r"|(?<![\\$])\$(?=[^\s$`])(.+?)(?<=[^\s\\$])\$(?![\d$])",
    re.DOTALL)
MARKDOWN_ESCAPE = re.compile(r"\\[!-/:-@\[-`{-~]")
OPERATORNAME = re.compile(r"\\operatorname\*?\{([^{}]*)\}")
LESS_THAN_LETTER = re.compile(r"<(?=[A-Za-z])")
TAG_IN_ALIGNED = re.compile(r"\\begin\{aligned\}(?:(?!\\end\{aligned\}).)*?\\tag\b", re.DOTALL)
ALIGNED = re.compile(r"\\begin\{aligned\}(.*?)\\end\{aligned\}", re.DOTALL)
TAG = re.compile(r"\\tag\*?\{[^{}]*\}")
ROW_BREAK_AT_LINE_END = re.compile(r"(?m)\\[ \t]*$")
CONTAINER = re.compile(r"[ \t>]*")
FIX_HINT = "; python3 scripts/check_lean_docs.py --fix repairs this"
MATH_MESSAGE = "use fenced math for displays and dollar-backtick delimiters for inline formulas" + FIX_HINT
DOLLAR_MESSAGE = ("write this formula as $`...`$; GitHub renders $...$ only after a space or ( and "
                  "before a non-word character, pairs a * with emphasis, and drops the backslash of a "
                  "Markdown escape such as \\{ or \\,")
MAX_LEAN_REPORT_BYTES = 200 * 1024


def cell_count(line):
    return len(re.split(r"(?<!\\)\|", line.strip(" >\t").removeprefix("|").removesuffix("|")))


def source_lines(source):
    return re.split(r"\r\n?|\n", source)


def math_errors(tex, display):
    if "\\operatorname" in tex:
        fixable = "\\operatorname" not in OPERATORNAME.sub("", tex)
        yield ("write named operators as \\mathop{\\mathrm{...}}; GitHub rejects \\operatorname"
               + (FIX_HINT if fixable else ""))
    if TAG_IN_ALIGNED.search(tex):
        yield ("place \\tag outside the aligned environment; GitHub rejects it inside"
               + (FIX_HINT if len(TAG.findall(tex)) == 1 else ""))
    if display and LESS_THAN_LETTER.search(tex):
        yield "write \\lt before a letter in display math; GitHub reads <letter as an HTML tag" + FIX_HINT
    if display and ROW_BREAK_AT_LINE_END.search(tex):
        yield ("start each continued row with \\\\ instead of ending the line before it with a "
               "backslash; GitHub adds one at the line break" + FIX_HINT)


def needs_backticks(text, form):
    body = form.group(5)
    before = text[form.start() - 1:form.start()]
    after = text[form.end():form.end() + 1]
    return bool(MARKDOWN_ESCAPE.search(body) or "\\operatorname" in body or "*" in body
                or (before and not before.isspace() and before != "(")
                or (after and (after.isalnum() or after == "_")))


def check_document(root, path, source):
    for number, line in enumerate(source.split("\n"), 1):
        if CONTROL.search(line):
            yield number, "unexpected control character in Markdown; check for a damaged TeX command" + FIX_HINT
    lines = source_lines(source)
    lean_doc = path.parts[0] == "lean" or LEAN_DOC.search(path.stem)
    if lean_doc and len(source.encode("utf-8")) > MAX_LEAN_REPORT_BYTES:
        yield 1, "split this Lean report into linked pages so GitHub keeps its Preview"

    for token in MARKDOWN.parse(source):
        if token.type == "table_open":
            start, end = token.map
            columns = cell_count(lines[start + 1])
            for row in range(start + 2, end):
                actual = cell_count(lines[row])
                if actual != columns:
                    yield row + 1, f"table row has {actual} cells, expected {columns}; check literal pipes"

        if token.type == "fence":
            start, end = token.map
            if token.markup[0] == "~" and start and lines[start - 1].strip(" >\t"):
                yield start + 1, "open this block with ``` or add a blank line above; the site shows it as plain text"
            info = token.info.strip().lower().split()
            if not info or info[0] not in {"lean", "lean4", "math"}:
                continue
            marker = re.escape(token.markup[0])
            if not re.fullmatch(marker + r"{" + str(len(token.markup)) + r",}", lines[end - 1].strip(" >\t")):
                yield start + 1, f"unclosed {info[0]} fence"
            if info[0] in {"lean", "lean4"}:
                previous = next((line.strip(" >\t") for line in reversed(lines[:start]) if line.strip(" >\t")), "")
                if previous != "**Lean excerpt**":
                    yield start + 1, "label Lean excerpts or put runnable code in a linked .lean file"
            else:
                for message in math_errors(token.content, display=True):
                    yield start + 1, message

        if token.type != "inline":
            continue
        start = token.map[0] + 1
        if RUN_IN_MATH_FENCE.search(token.content):
            yield start, "put the math fence language and the closing fence on separate lines"
        forms = list(INLINE_FORMS.finditer(token.content))
        prose = token.content
        for form in reversed(forms):
            if form.group(2) is not None or form.group(3) is not None:
                prose = prose[:form.start()] + "CODE" + prose[form.end():]
        if BACKSLASH_MATH.search(prose) or DOLLAR_DISPLAY.search(prose):
            yield start, MATH_MESSAGE
        for form in forms:
            if form.group(2) is not None:
                for message in math_errors(form.group(2), display=False):
                    yield start, message
            elif form.group(5) is not None and needs_backticks(token.content, form):
                yield start, DOLLAR_MESSAGE + (FIX_HINT if "`" not in form.group(5) else "")
        for child in token.children or ():
            if child.type != "link_open":
                continue
            href = child.attrGet("href")
            url = urlsplit(href)
            target = unquote(url.path)
            if not url.netloc and not url.scheme and target.endswith(".lean"):
                if target.startswith("/") or not (root / path.parent / target).is_file():
                    yield start, f"broken relative Lean source link: {href}"


def move_tag_out_of_aligned(match):
    inner = match.group(1)
    tag = TAG.search(inner)
    if not tag:
        return match.group(0)
    inner = inner[:tag.start()].rstrip(" \t") + inner[tag.end():]
    return "\\begin{aligned}" + inner + "\\end{aligned} " + tag.group(0)


def repair_math(tex, display):
    tex = OPERATORNAME.sub(r"\\mathop{\\mathrm{\1}}", tex)
    if not display:
        return tex
    if len(TAG.findall(tex)) == 1:
        tex = ALIGNED.sub(move_tag_out_of_aligned, tex)
    return LESS_THAN_LETTER.sub(r"\\lt ", tex)


def move_row_breaks(rows):
    rows = list(rows)
    for index, row in enumerate(rows):
        ending = "\r" if row.endswith("\r") else ""
        stripped, moved = row.rstrip(" \t\r"), []
        while True:
            count = len(stripped) - len(stripped.rstrip("\\"))
            if not count:
                break
            moved.insert(0, stripped[-count:])
            stripped = stripped[:-count].rstrip(" \t")
        if not moved:
            continue
        rows[index] = stripped + ending
        if index + 1 < len(rows):
            following = rows[index + 1]
            prefix = CONTAINER.match(following).group()
            rows[index + 1] = prefix + " ".join(moved) + " " + following[len(prefix):]
    return rows


def math_fences(source):
    return [token for token in MARKDOWN.parse(source)
            if token.type == "fence" and token.map and token.info.strip().lower().split()[:1] == ["math"]]


def display_block(lines, index, protected):
    line = lines[index]
    prefix = CONTAINER.match(line).group()
    bare = line[len(prefix):].rstrip(" \t\r")
    if bare == "\\[":
        closer = "\\]"
        first_rest = ""
    elif bare.startswith("$$"):
        closer = "$$"
        first_rest = bare[2:]
        if first_rest.endswith("$$") and "$$" not in first_rest[:-2] and first_rest[:-2].strip():
            return index, index, [prefix + "```math", prefix + first_rest[:-2].strip(), prefix + "```"]
        if "$$" in first_rest:
            return None
    else:
        return None
    body = [prefix + first_rest.strip()] if first_rest.strip() else []
    for end in range(index + 1, len(lines)):
        other = lines[end]
        if end in protected or not other.strip(" >\t\r") or not other.startswith(prefix):
            return None
        tail = other.rstrip(" \t\r")
        if closer == "\\]":
            if tail[len(prefix):].strip() == "\\]":
                return index, end, [prefix + "```math", *body, other.replace("\\]", "```", 1)]
            if "\\]" in other:
                return None
        else:
            if tail.endswith("$$"):
                head = tail[:-2]
                if "$$" in head:
                    return None
                last = [head.rstrip()] if head.strip(" >\t") else []
                return index, end, [prefix + "```math", *body, *last, prefix + "```"]
            if "$$" in other:
                return None
        body.append(other)
    return None


def fence_displays(source):
    lines = source.split("\n")
    protected = set()
    for token in MARKDOWN.parse(source):
        if token.type in {"fence", "code_block", "html_block"} and token.map:
            protected.update(range(*token.map))
    blocks, index = [], 0
    while index < len(lines):
        found = None if index in protected else display_block(lines, index, protected)
        if found:
            blocks.append(found)
            index = found[1] + 1
        else:
            index += 1
    for _ in range(3):
        if not blocks:
            break
        result, spans, previous = [], [], 0
        for first, last, replacement in blocks:
            result += lines[previous:first]
            spans.append((len(result), len(result) + len(replacement)))
            result += replacement
            previous = last + 1
        result += lines[previous:]
        fences = {tuple(token.map) for token in math_fences("\n".join(result))}
        kept = [block for block, span in zip(blocks, spans) if span in fences]
        if len(kept) == len(blocks):
            return "\n".join(result)
        blocks = kept
    return "\n".join(lines)


def repair_inline(match):
    backticks, math, code, legacy, dollar = match.group(1, 2, 3, 4, 5)
    text = match.group(0)
    if math is not None:
        return "$" + backticks + repair_math(math, display=False) + backticks + "$"
    if code is not None:
        return text
    if dollar is not None and not needs_backticks(match.string, match):
        return text
    body = legacy if legacy is not None else dollar
    if "`" in body or not body.strip():
        return text
    return "$`" + repair_math(body.strip(), display=False) + "`$"


def repair_document(source):
    for char, escape in CONTROL_REPAIRS.items():
        source = source.replace(char, escape)
    if not any(marker in source for marker in ("\\(", "\\[", "$", "\\operatorname", "math")):
        return source

    if "\\[" in source or "$$" in source:
        source = fence_displays(source)

    lines = source.split("\n")
    for token in MARKDOWN.parse(source):
        if token.type != "inline" or not token.map:
            continue
        start, end = token.map
        lines[start:end] = INLINE_FORMS.sub(repair_inline, "\n".join(lines[start:end])).split("\n")
    source = "\n".join(lines)

    lines = source.split("\n")
    for token in reversed(math_fences(source)):
        start, end = token.map
        closed = end - 1 > start and lines[end - 1].strip(" >\t\r").startswith(token.markup)
        last = end - 1 if closed else end
        body = lines[start + 1:last]
        repaired = move_row_breaks(repair_math("\n".join(body), display=True).split("\n"))
        if repaired != body:
            lines[start + 1:last] = repaired
    return "\n".join(lines)


MARKDOWN_GLOBS = ("*.md", "*.markdown", "*.mdx")
FULL_CHECK_INPUTS = {"scripts/check_lean_docs.py", "scripts/test_check_lean_docs.py",
                     ".github/workflows/lean-docs.yml"}


def changed_markdown(status):
    fields = status.split("\0")
    names = []
    for code, name in zip(fields[0::2], fields[1::2]):
        if name in FULL_CHECK_INPUTS or (code == "D" and name.endswith(".lean")):
            return None
        if code != "D" and Path(name).suffix in (".md", ".markdown", ".mdx"):
            names.append(name)
    return [name for name in names if (ROOT / name).is_file()]


def change_base(root, commit):
    result = subprocess.run(["git", "merge-base", commit, "HEAD"], cwd=root, capture_output=True, text=True)
    return result.stdout.strip() or commit


def main():
    parser = argparse.ArgumentParser(description="Check Markdown, Lean links and mathematical formatting.")
    parser.add_argument("--fix", action="store_true",
                        help="repair legacy delimiters, dollar-sign math, damaged TeX escapes and "
                             "GitHub-rejected math in place, then check")
    parser.add_argument("--changed-since", metavar="COMMIT",
                        help="check only Markdown changed on HEAD since it left this commit or branch "
                             "(empty: every file)")
    arguments = parser.parse_args()
    names = None
    if arguments.changed_since and arguments.changed_since.strip("0"):
        status = subprocess.check_output(
            ["git", "diff", "--no-renames", "--name-status", "-z",
             change_base(ROOT, arguments.changed_since), "HEAD"],
            cwd=ROOT).decode("utf-8").rstrip("\0")
        names = changed_markdown(status) if status else []
    if names is None:
        names = subprocess.check_output(
            ["git", "ls-files", "-z", "--", *MARKDOWN_GLOBS], cwd=ROOT
        ).decode("utf-8").split("\0")
    paths = [Path(name) for name in names if name]
    if arguments.fix:
        rewritten = []
        for path in paths:
            source = (ROOT / path).read_text(encoding="utf-8")
            fixed = repair_document(source)
            if fixed != source:
                (ROOT / path).write_text(fixed, encoding="utf-8")
                rewritten.append(path)
        print(f"Repaired {len(rewritten)} files.")
        for path in rewritten:
            print(f"  {path}")
    errors = [
        f"{path}:{line}: {message}"
        for path in paths
        for line, message in check_document(ROOT, path, (ROOT / path).read_text(encoding="utf-8"))
    ]
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Checked GitHub math delimiters, Markdown tables, Lean fences, and source links across {len(paths)} files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
