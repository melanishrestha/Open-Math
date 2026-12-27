from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager, suppress
from dataclasses import dataclass, field
import html
import functools
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
from queue import LifoQueue
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
from urllib.parse import quote, unquote, urlsplit
import xml.etree.ElementTree as ET
import zlib


ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "https://github.com/melanishrestha/Open-Math"
DEFAULT_URL = "https://melanishrestha.github.io/Open-Math/"
SITE_NAME = "Open-Math"
READER = "markdown+gfm_auto_identifiers+autolink_bare_uris+tex_math_single_backslash+tex_math_dollars+task_lists-smart"
STATUS_LABELS = {
    "full": "Lean: formalized stated result",
    "partial": "Lean: partial formalization",
    "none": "Lean: not formalized",
}


@dataclass(frozen=True)
class ExternalCredit:
    name: str
    url: str
    preparation: str = ""


EXTERNAL_CREDIT: dict[str, ExternalCredit] = {}
UNRANKED_SCOPES: dict[str, str] = {}
SCOPE_LABELS = {
    "partial": "Partial result on an open problem",
    "supplement": "Unranked supplement",
    "priority": "Unranked pending priority review",
    "earlier": "Earlier partial result",
}
SCOPE_NOTES = {
    "partial": "This result covers part of the problem. The general conjecture remains open.",
    "supplement": "Unranked supplement to a theorem established in the literature.",
    "priority": "Unranked pending review of an earlier public proof claim.",
    "earlier": "Earlier partial result. See the result page for later work on the general question.",
}


def catalogue_scope(slug: str, *, partial_category: str | None = None) -> str:
    if partial_category is not None:
        return "earlier" if partial_category == "Earlier partial results" else "partial"
    return UNRANKED_SCOPES.get(slug, "result")


PARTIAL_CATEGORIES = {"erdos-11": "Number theory"}
SOURCE_TITLES = {
    "CONTENTS.md": "Open-Math catalogue",
    "HISTORY.md": "Research history",
    "docs/verification.md": "Verification and reproducible checks",
    "docs/lean-status.md": "Lean formalization status",
    "docs/lean-status-written.md": "Written results without Lean formalization",
    "docs/formalization.md": "Lean formalization guide",
}

LEAN_STATUS_WRITTEN = "docs/lean-status-written.md"
LEAN_STATUS_PAGES = ("docs/lean-status.md", LEAN_STATUS_WRITTEN)
STATUS_LABEL_SLUGS = {
    "Squarefree shifts": "squarefree-shifts",
    "Ordered local lemma": "ordered-local-lemma",
    "Erdős Problem 11": "erdos-11",
}


def landing_lean_status(source_text: str) -> str:
    explicit = re.search(r"(?im)^\*\*Lean status:\*\*\s*(\w+)\b", source_text)
    if explicit:
        status = explicit.group(1).lower()
        if status not in STATUS_LABELS:
            raise ValueError(f"Unknown landing-page Lean status: {status}")
        return status
    if re.search(r"(?:no Lean formalization|not (?:yet )?formalized|pending Lean formalization)", source_text, re.I):
        return "none"
    raise ValueError("Landing page needs an explicit Lean status")


def escape(value: object) -> str:
    return html.escape(str(value), quote=True)


def nodes(value):
    stack = [value]
    while stack:
        value = stack.pop()
        if isinstance(value, dict):
            yield value
            value = value.get("c")
        if isinstance(value, list):
            stack.extend(item for item in reversed(value) if isinstance(item, (dict, list)))


def plain(value, *, skip_links=False) -> str:
    if isinstance(value, list):
        return "".join(plain(item, skip_links=skip_links) for item in value)
    if not isinstance(value, dict):
        return ""
    kind = value.get("t")
    content = value.get("c", [])
    if kind == "Str":
        return content
    if kind in {"Space", "SoftBreak", "LineBreak"}:
        return " "
    if kind in {"Code", "CodeBlock", "Math"}:
        return content[-1]
    if kind in {"Link", "Image"}:
        return "" if skip_links else plain(content[1])
    if kind == "Header":
        return plain(content[2])
    if kind in {"RawInline", "RawBlock"}:
        return ""
    result = plain(content, skip_links=skip_links)
    if kind in {"Para", "Plain", "BlockQuote"}:
        return result + " "
    return result


def clean_text(value: str) -> str:
    return re.sub(r"\s+", " ", value).strip()


def excerpt(value: str, limit=185) -> str:
    value = clean_text(value)
    if len(value) <= limit:
        return value
    return value[: limit - 1].rsplit(" ", 1)[0].rstrip(".,;:") + "…"


def slugify(value: str) -> str:
    value = unicodedata.normalize("NFKD", value).encode("ascii", "ignore").decode()
    return re.sub(r"[^a-z0-9]+", "-", value.lower()).strip("-")


def git(*args: str) -> str:
    result = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else ""


def source_dates(sources):
    commits = [line.split(" ") for line in
               git("log", "--topo-order", "--format=%H %P %cI", "HEAD", "--").splitlines()]
    pairs = [(commit, parent) for commit, *parents, _ in commits for parent in parents]
    history = subprocess.run(
        ["git", "-C", str(ROOT), "-c", "core.quotePath=true", "diff-tree", "--stdin", "--always",
         "--root", "-r", "--name-only", "--no-renames"],
        input="".join(f"{commit} {parent}".strip() + "\n" for commit, parent in pairs), capture_output=True, text=True)
    changes, names = [], None
    headers = {commit for commit, *_ in commits}
    for line in history.stdout.splitlines():
        if line in headers:
            names = set()
            changes.append(names)
        elif line in sources:
            names.add(line)
    if history.returncode or not changes or len(changes) != len(pairs):
        return {}
    changed = dict(zip(pairs, changes))
    dates = {}
    waiting = {commits[0][0]: set(sources)}
    for commit, *parents, date in commits:
        paths = waiting.pop(commit, None)
        for parent in parents:
            if not paths:
                break
            differ = paths & changed[commit, parent]
            paths -= differ
            if parent in waiting:
                waiting[parent] |= paths
            else:
                waiting[parent] = paths
            paths = differ
        if paths:
            dates.update(dict.fromkeys(paths, date))
    return dates


@functools.cache
def pandoc_renders_tag() -> bool:
    result = subprocess.run(
        ["pandoc", "--from", "markdown", "--to", "html5", "--mathml"],
        input="$$a=b \\tag{1}$$", capture_output=True, text=True,
    )
    return result.returncode == 0 and "Could not convert TeX math" not in result.stderr


TAG = re.compile(r"\\tag\*?\{([^{}]*)\}")


def portable_tags(formula: str) -> str:
    if "\\tag" not in formula or pandoc_renders_tag():
        return formula
    return TAG.sub(lambda match: "\\qquad(\\text{" + match.group(1) + "})", formula)


def prepare_math(formula: str) -> str:
    formula = re.sub(r"\{\\(rm|bf|cal)(?![A-Za-z])\s*([^{}]+)\}", r"{\\math\1{\2}}", formula)
    return portable_tags(re.sub(r"\\Bigl(?![A-Za-z]|\s*\.)", r"\\Big", formula))


def pandoc(arguments, *, text=None) -> str:
    result = subprocess.run(["pandoc", *arguments], input=text, capture_output=True, text=True)
    check_pandoc(result.stderr, result.returncode)
    return result.stdout


def check_pandoc(stderr, status):
    if status:
        raise RuntimeError(stderr.strip() or "Pandoc failed")
    if "Could not convert TeX math" in stderr:
        raise RuntimeError("A formula could not be rendered as MathML:\n" + stderr.strip())
    if stderr.strip():
        print(stderr.strip(), file=sys.stderr)


class ConversionCache:
    UNUSED_DAYS = 14

    def __init__(self, directory: Path, *identity: bytes):
        self.directory = directory
        self.identity = b"".join(hashlib.sha256(part).digest() for part in identity)

    def path(self, mode: str, data: bytes) -> Path:
        name = hashlib.sha256(self.identity + mode.encode() + b"\0" + data).hexdigest()
        return self.directory / name[:2] / name[2:]

    def get(self, path: Path) -> str | None:
        try:
            output = zlib.decompress(path.read_bytes()).decode()
        except (OSError, zlib.error, UnicodeDecodeError):
            return None
        with suppress(OSError):
            os.utime(path)
        return output

    def put(self, path: Path, output: bytes):
        temporary = None
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
                temporary = stream.name
                stream.write(zlib.compress(output, 1))
            os.replace(temporary, path)
        except OSError:
            if temporary:
                Path(temporary).unlink(missing_ok=True)

    def prune(self):
        oldest = time.time() - self.UNUSED_DAYS * 86400
        for path in self.directory.glob("??/*"):
            with suppress(OSError):
                if path.stat().st_mtime < oldest:
                    path.unlink()


@contextmanager
def pandoc_pool(count, cache_directory=None):
    version = subprocess.check_output(["pandoc", "--version"], text=True)
    if "+lua" not in version:
        yield None
        return
    worker = ROOT / "site/pandoc-worker.lua"
    cache = cache_directory and ConversionCache(
        cache_directory, version.encode(), worker.read_bytes(), READER.encode())
    available = LifoQueue()
    with ExitStack() as stack:
        for _ in range(count):

            errors = stack.enter_context(tempfile.TemporaryFile(buffering=0))
            proc = stack.enter_context(subprocess.Popen(
                ["pandoc", "lua", str(worker), READER],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors))
            available.put((proc, errors))

        def convert(mode, data):
            path = cache and cache.path(mode, data)
            if path and (output := cache.get(path)) is not None:
                return output + "\n"
            proc, errors = available.get()
            try:
                proc.stdin.write(f"{mode} {len(data)}\n".encode() + data)
                proc.stdin.flush()
                size = proc.stdout.readline()
                if not size:
                    errors.seek(0)
                    raise RuntimeError(errors.read().decode() or "Pandoc stopped unexpectedly")
                output = proc.stdout.read(int(size))
                if len(output) != int(size):
                    raise RuntimeError("Incomplete Pandoc response")
                if errors.tell():
                    errors.seek(0)
                    diagnostic = errors.read().decode()
                    errors.seek(0)
                    errors.truncate()
                    check_pandoc(diagnostic, 0)
                elif path:
                    cache.put(path, output)
                return output.decode() + "\n"
            finally:
                available.put((proc, errors))

        yield convert
        while not available.empty():
            proc, errors = available.get()
            proc.stdin.close()
            status = proc.wait()
            errors.seek(0)
            check_pandoc(errors.read().decode(), status)
    if cache:
        cache.prune()


def read_markdown(arguments, *, text=None) -> dict:
    return parse_markdown(pandoc(["--from", READER, "--to", "json", *arguments], text=text))


def parse_markdown(data):
    ast = json.loads(data)
    for node in nodes(ast["blocks"]):
        if node.get("t") == "CodeBlock" and node["c"][0][1] == ["math"]:
            tex = node["c"][1]
            node.update(t="Para", c=[{"t": "Math", "c": [{"t": "DisplayMath"}, tex]}])
        elif node.get("t") == "Math" and node["c"][0]["t"] == "InlineMath":
            tex = node["c"][1]
            if tex.startswith("`") and tex.endswith("`"):
                node["c"][1] = tex[1:-1]
    return ast


@dataclass
class Document:
    source: str
    route: str
    ast: dict
    title: str
    lastmod: str


@dataclass
class Result:
    slug: str
    title: str
    category: str
    status: str
    summary: str
    summary_blocks: list = field(default_factory=list)
    scope: str = "result"
    search: str = ""
    checked_scope: str = ""


class Builder:
    def __init__(self, output: Path, base_url: str, workers: int, cache: Path | None = None):
        self.output = output.resolve()
        self.base_url = base_url.rstrip("/") + "/"
        self.base_path = urlsplit(self.base_url).path
        self.workers = workers
        self.cache = cache
        self.convert = None
        self.documents: dict[str, Document] = {}
        self.groups: dict[str, list[Document]] = {}
        self.results: list[Result] = []
        self.result_map: dict[str, Result] = {}
        self.pages: list[dict] = []
        self.copied_files: set[str] = set()
        self.commit = git("rev-parse", "HEAD")
        self.commit_date = git("show", "-s", "--format=%cI", "HEAD")
        self.source_dirty = bool(git("status", "--porcelain", "--untracked-files=normal"))

    def url(self, route="") -> str:
        return self.base_path + route

    def canonical(self, route="") -> str:
        return self.base_url + route

    @staticmethod
    def route_for(source: str) -> str:
        if source == "README.md":
            return ""
        if source == "CONTENTS.md":
            return "catalogue/"
        if source == "HISTORY.md":
            return "history/"
        path = PurePosixPath(source)
        if path.name.lower() == "readme.md":
            return str(path.parent).lower() + "/"
        return str(path.with_suffix("")).lower() + "/"

    def read_document(self, document: Document):
        if document.ast:
            return
        source = document.source
        if self.convert:
            document.ast = parse_markdown(self.convert("read", (ROOT / source).read_bytes()))
        else:
            document.ast = read_markdown([str(ROOT / source)])
        title = next((plain(node) for node in document.ast["blocks"] if node.get("t") == "Header"), PurePosixPath(source).stem)
        document.title = SOURCE_TITLES.get(source, clean_text(title))
        if not document.lastmod:
            document.lastmod = git("log", "-1", "--format=%cI", "--", source)

    def read_sources(self):
        sources = {"README.md", "CONTENTS.md", "HISTORY.md"}
        sources.update(path.relative_to(ROOT).as_posix() for path in (ROOT / "results").rglob("*.md"))
        sources.update(path.relative_to(ROOT).as_posix() for path in (ROOT / "docs").rglob("*.md"))

        dates = source_dates(sources)
        for source in sorted(sources):
            document = Document(source, self.route_for(source), {}, "", dates.get(source, ""))
            self.documents[source] = document
            parts = source.split("/", 2)
            if parts[0] == "results" and len(parts) == 3:
                self.groups.setdefault(parts[1], []).append(document)
        routes = [document.route for document in self.documents.values()]
        if len(routes) != len(set(routes)):
            raise ValueError("Two source documents produce the same public route")
        for source in ("README.md", "CONTENTS.md", "docs/partial-results.md", *LEAN_STATUS_PAGES):
            if source in self.documents:
                self.read_document(self.documents[source])

    @staticmethod
    def result_slug(value, source: str = "") -> str | None:
        for node in nodes(value):
            if node.get("t") == "Link":
                href = node["c"][2][0]
                if href.startswith(f"{REPOSITORY}/blob/main/results/"):
                    href = href.removeprefix(f"{REPOSITORY}/blob/main/")
                elif source:
                    href = posixpath.normpath(posixpath.join(posixpath.dirname(source), href))
                match = re.match(r"results/([^/]+)(?:/|$)", href)
                if match:
                    return match.group(1)
        return None

    def readme_result_entries(self) -> list[tuple[int, str, str]]:
        expected = ["Problem", "Lean verification status"] * 2
        tables = []
        for block in self.documents["README.md"].ast["blocks"]:
            if block.get("t") != "Table":
                continue
            head = block["c"][3][1]
            if head and [clean_text(plain(cell[-1])) for cell in head[0][1]] == expected:
                tables.append(block)
        if not 1 <= len(tables) <= 2:
            raise ValueError("README needs a ranked four-column result table, optionally followed by one dropdown table")
        entries = []
        seen = set()
        for table in tables:
            rows = [row[1] for body in table["c"][4] for row in body[3]]
            if not rows or any(len(row) != 4 for row in rows):
                raise ValueError("README result rows need four columns")
            for offset in (0, 2):
                for index, row in enumerate(rows):
                    problem, verification = row[offset][-1], row[offset + 1][-1]
                    text = clean_text(plain(verification))
                    if not clean_text(plain(problem)) and not text and offset == 2 and index == len(rows) - 1:
                        continue
                    slug = self.result_slug(problem)
                    rank_text = clean_text(plain(problem, skip_links=True))
                    match = re.fullmatch(r"([1-9][0-9]*)\.", rank_text)
                    if not slug or not match or text not in {"✅", "🟢", "🟡", "⬜"}:
                        raise ValueError(f"Invalid README result pair: {slug}, {rank_text!r}, {text!r}")
                    rank = int(match[1])
                    if rank != len(entries) + 1:
                        raise ValueError(f"Invalid README rank for {slug}: {rank}, expected {len(entries) + 1}")
                    if slug in seen:
                        raise ValueError(f"Duplicate README result row: {slug}")
                    seen.add(slug)
                    entries.append((rank, slug, text))
        return entries

    def catalogue_order(self, results):
        order = [slug for _, slug, _ in self.readme_result_entries()]
        for source in ("docs/partial-results.md", "README.md"):
            for link in nodes(self.documents[source].ast["blocks"]):
                if link.get("t") == "Link":
                    slug = self.result_slug(link, source)
                    if slug in results and slug not in order:
                        order.append(slug)
        return order + [slug for slug in results if slug not in order]

    def read_results(self):
        category = "Mathematics"
        found: dict[str, Result] = {}
        for block in self.documents["CONTENTS.md"].ast["blocks"]:
            if block.get("t") == "Header" and block["c"][0] == 2:
                category = clean_text(plain(block))
            elif block.get("t") == "Table":
                for body in block["c"][4]:
                    for row in body[3]:
                        cells = row[1]
                        if len(cells) < 3:
                            continue
                        slug = self.result_slug(cells[0][-1])
                        if not slug:
                            continue
                        if slug in found:
                            raise ValueError(f"Duplicate catalogue entry for {slug}")
                        status_text = plain(cells[2][-1])
                        if any(token in status_text for token in ("◐", "🟡", "🟢", "Partial")):
                            status = "partial"
                        elif "☑" in status_text or "✅" in status_text or "Formalized" in status_text or "Complete" in status_text:
                            status = "full"
                        elif "☐" in status_text or "⬜" in status_text or "Not formalized" in status_text:
                            status = "none"
                        else:
                            raise ValueError(f"Unrecognized Lean status for {slug}: {status_text!r}")
                        found[slug] = Result(
                            slug, clean_text(plain(cells[0][-1])), category, status,
                            clean_text(plain(cells[1][-1])), cells[1][-1],
                            scope=catalogue_scope(slug),
                        )
            elif block.get("t") == "BulletList" and "partial" in category.lower():
                for item in block["c"]:
                    slug = self.result_slug(item)
                    if not slug:
                        continue
                    landing = self.documents.get(f"results/{slug}/README.md")
                    if not landing:
                        raise ValueError(f"No landing page for {slug}")
                    self.read_document(landing)
                    source_text = (ROOT / landing.source).read_text()
                    try:
                        status = landing_lean_status(source_text)
                    except ValueError as error:
                        raise ValueError(f"Partial result {slug} needs an explicit Lean status in its README") from error
                    summary_item = json.loads(json.dumps(item))
                    if summary_item[0].get("t") in {"Plain", "Para"}:
                        lead = summary_item[0]["c"]
                        if lead and self.result_slug(lead[0]) == slug:
                            lead.pop(0)
                            while lead and clean_text(plain(lead[0])) in {"", ".", ":", "—"}:
                                lead.pop(0)
                    summary = clean_text(plain(summary_item))
                    if slug in found:
                        raise ValueError(f"Duplicate catalogue entry for {slug}")
                    found[slug] = Result(
                        slug, landing.title, PARTIAL_CATEGORIES.get(slug, category), status,
                        summary, summary_item, scope=catalogue_scope(slug, partial_category=category),
                    )
        landing_slugs = {PurePosixPath(source).parts[1] for source in self.documents if re.fullmatch(r"results/[^/]+/README\.md", source)}
        if set(found) != landing_slugs:
            raise ValueError(f"Catalogue/landing-page mismatch: missing {sorted(landing_slugs - set(found))}, extra {sorted(set(found) - landing_slugs)}")
        for slug, result in found.items():
            if result.scope != "result":
                continue
            source = (ROOT / "results" / slug / "README.md").read_text()
            if re.search(r"(?im)^\*\*Lean status:\*\*", source) and landing_lean_status(source) != result.status:
                raise ValueError(f"Stale landing-page Lean status for {slug}")
        self.check_authoritative_statuses(found)
        alias_file = ROOT / "site" / "search-aliases.json"
        aliases = json.loads(alias_file.read_text()) if alias_file.exists() else {}
        if not isinstance(aliases, dict) or any(not isinstance(value, list) or any(not isinstance(alias, str) for alias in value) for value in aliases.values()):
            raise ValueError("Search aliases must map result slugs to arrays of strings")
        unknown_aliases = set(aliases) - set(found)
        if unknown_aliases:
            raise ValueError(f"Search aliases reference unknown results: {sorted(unknown_aliases)}")
        order = self.catalogue_order(found)
        for slug in order:
            result = found[slug]
            search_parts = [result.title, result.category, result.summary, slug.replace("-", " ")]
            search_parts.extend(aliases.get(slug, []))
            search_parts.append(result.checked_scope)
            result.search = " ".join(search_parts)
        self.results = [found[slug] for slug in order]
        self.result_map = found

    def check_authoritative_statuses(self, results: dict[str, Result]):
        checked = set()
        for page in LEAN_STATUS_PAGES:
            if page not in self.documents:
                raise ValueError(f"Missing Lean status page: {page}")
            table = next((block for block in self.documents[page].ast["blocks"] if block.get("t") == "Table"), None)
            if table is None:
                raise ValueError(f"The Lean status page {page} has no summary table")
            for body in table["c"][4]:
                for row in body[3]:
                    cells = row[1]
                    if len(cells) < 3:
                        raise ValueError(f"Missing status or scope in {page}")
                    label = clean_text(plain(cells[0][-1]))
                    slug = next((slug for name, slug in STATUS_LABEL_SLUGS.items() if label == name or label.startswith(name + " (")), None)
                    if slug is None or slug not in results:
                        raise ValueError(f"Map the Lean summary label to its result slug: {label!r}")
                    if slug in checked:
                        raise ValueError(f"Duplicate authoritative Lean summary row for {slug}")
                    text = clean_text(plain(cells[1][-1]))
                    status = "full" if text.startswith("Complete") else "partial" if text.startswith("Partial") else "none" if text == "Not formalized" else None
                    if status is None:
                        raise ValueError(f"Unknown authoritative Lean status: {label}: {text}")
                    expected_page = LEAN_STATUS_WRITTEN if status == "none" else LEAN_STATUS_PAGES[0]
                    if page != expected_page:
                        raise ValueError(f"Move the {text!r} row for {slug} from {page} to {expected_page}")
                    if results[slug].status != status:
                        raise ValueError(f"Stale catalogue status for {slug}: {results[slug].status}; {page} says {status}. Reconcile the source indexes before publishing.")
                    results[slug].checked_scope = clean_text(plain(cells[2][-1]))
                    checked.add(slug)
        ranked = {slug for slug, result in results.items() if result.scope == "result"}

        summary_required = ranked | {slug for slug, result in results.items() if result.status != "none"}
        if not summary_required <= checked:
            raise ValueError(f"Lean status summary mismatch: missing {sorted(summary_required - checked)}")
        readme_checked = set()
        for _, slug, text in self.readme_result_entries():
            if slug not in results:
                raise ValueError(f"Unknown README result: {slug}")
            status = {"✅": "full", "🟢": "partial", "🟡": "partial", "⬜": "none"}[text]
            if status != results[slug].status:
                raise ValueError(f"Stale README Lean status for {slug}: {text!r}; expected {results[slug].status}")
            readme_checked.add(slug)
        if readme_checked != ranked:
            raise ValueError(f"README result table does not match current catalogue: {sorted(readme_checked ^ ranked)}")

    def resolve_link(self, raw: str, source: str, *, image=False) -> str:
        if not raw or raw.startswith(("#", "mailto:", "tel:", "data:", "//")):
            return raw
        parsed = urlsplit(raw)
        if parsed.scheme or parsed.netloc:
            return raw
        path = unquote(parsed.path)
        target = posixpath.normpath(posixpath.join(posixpath.dirname(source), path).lstrip("/"))
        if target == ".." or target.startswith("../"):
            raise ValueError(f"Source link escapes repository: {source}: {raw}")
        if path.endswith("/") or (ROOT / target).is_dir():
            landing = posixpath.normpath(posixpath.join(target, "README.md"))
            if landing in self.documents:
                target = landing
        suffix = ("?" + parsed.query if parsed.query else "") + ("#" + parsed.fragment if parsed.fragment else "")
        if target in self.documents:
            return self.url(self.documents[target].route) + suffix
        target_path = ROOT / target
        if not target_path.exists():

            root_target = posixpath.normpath(path.lstrip("/"))
            if root_target != ".." and not root_target.startswith("../") and (ROOT / root_target).exists():
                target, target_path = root_target, ROOT / root_target
                if target in self.documents:
                    return self.url(self.documents[target].route) + suffix
            else:
                raise ValueError(f"Broken source link: {source}: {raw}")
        if target_path.suffix.lower() in {".pdf", ".png", ".jpg", ".jpeg", ".webp", ".gif", ".svg"}:
            self.copied_files.add(target)
            return self.url("files/" + quote(target)) + suffix
        kind = "tree" if target_path.is_dir() else "blob"
        return f"{REPOSITORY}/{kind}/main/{quote(target)}" + suffix

    def render_blocks(self, blocks: list, source: str, *, strip_title=False) -> tuple[str, list]:
        ast = self.documents[source].ast.copy()
        ast["blocks"] = blocks if strip_title else json.loads(json.dumps(blocks))
        if strip_title and ast["blocks"] and ast["blocks"][0].get("t") == "Header" and ast["blocks"][0]["c"][0] == 1:
            ast["blocks"].pop(0)
        toc = []
        for node in nodes(ast["blocks"]):
            if node.get("t") in {"Link", "Image"}:
                node["c"][2][0] = self.resolve_link(node["c"][2][0], source, image=node["t"] == "Image")
            elif node.get("t") == "Header":
                node["c"][0] = max(2, node["c"][0])
                if node["c"][0] <= 3:
                    toc.append((node["c"][0], node["c"][1][0], clean_text(plain(node))))
            elif node.get("t") == "Math":
                node["c"][1] = prepare_math(node["c"][1])
        data = json.dumps(ast, ensure_ascii=False, separators=(",", ":"))
        if self.convert:
            rendered = self.convert("render", data.encode())
        else:
            rendered = pandoc(["--from", "json", "--to", "html5", "--mathml", "--wrap=none"], text=data)
        return rendered, toc

    def head(self, title: str, description: str, route: str, *, noindex=False) -> str:
        structured = {
            "@context": "https://schema.org",
            "@type": "CollectionPage" if not route else "WebPage",
            "name": title,
            "description": description,
            "url": self.canonical(route),
            "isPartOf": {"@type": "WebSite", "name": SITE_NAME, "url": self.base_url},
        }
        if route.startswith("results/"):
            slug = route.split("/")[1]
            if slug in EXTERNAL_CREDIT:
                attribution = EXTERNAL_CREDIT[slug]
                structured["creditText"] = (
                    f"Result and proof credited to {attribution.name}. Original report at {attribution.url}. "
                    f"{attribution.preparation}"
                ).rstrip()
        json_ld = json.dumps(structured, ensure_ascii=False).replace("<", "\\u003c")
        return f'''<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light">
<meta name="theme-color" content="#f7f9f8">
<title>{escape(title)}</title>
<meta name="description" content="{escape(description)}">
<meta name="robots" content="{'noindex,follow' if noindex else 'index,follow'}">
<link rel="canonical" href="{escape(self.canonical(route))}">
<meta property="og:type" content="{'website' if not route else 'article'}">
<meta property="og:site_name" content="{SITE_NAME}">
<meta property="og:title" content="{escape(title)}">
<meta property="og:description" content="{escape(description)}">
<meta property="og:url" content="{escape(self.canonical(route))}">
<meta name="twitter:card" content="summary">
<meta name="twitter:title" content="{escape(title)}">
<meta name="twitter:description" content="{escape(description)}">
<link rel="icon" type="image/svg+xml" href="{escape(self.url('assets/favicon.svg'))}">
<link rel="stylesheet" href="{escape(self.url('assets/site.css'))}">
<script type="application/ld+json">{json_ld}</script>
<script src="{escape(self.url('assets/site.js'))}" defer></script>'''

    def shell(self, content: str, *, title: str, description: str, route: str, source: str | None = None, noindex=False, page_class="detail-page") -> str:
        source_link = f'<a href="{REPOSITORY}/blob/main/{quote(source)}">View source</a>' if source else f'<a href="{REPOSITORY}">Source repository</a>'
        revision = f'<a href="{REPOSITORY}/commit/{self.commit}">Source {self.commit[:7]}</a>' if self.commit else ""
        if self.source_dirty:
            revision += '<span class="source-local-note">Local changes</span>'
        return f'''<!doctype html>
<html lang="en">
<head>
{self.head(title, description, route, noindex=noindex)}
</head>
<body class="{page_class}">
<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header">
  <div class="container header-inner">
    <a class="brand" href="{self.url()}"><img src="{self.url('assets/favicon.svg')}" alt="" width="28" height="28"><span>{SITE_NAME}</span></a>
    <nav class="site-nav" aria-label="Main navigation">
      <a href="{self.url()}">Results</a>
      <a href="{self.url('docs/verification/')}">Verification</a>
      <a href="{self.url('docs/lean-status/')}">Lean status</a>
      <a href="{REPOSITORY}">GitHub</a>
    </nav>
  </div>
</header>
<main id="main" class="container">
{content}
</main>
<footer class="site-footer">
  <div class="container footer-inner">
    <p><a href="{REPOSITORY}">{SITE_NAME}</a> · Lean 4 proofs and verification</p>
    <nav aria-label="Footer navigation">{source_link}<a href="{self.url('catalogue/#primary-sources')}">Primary sources</a><a href="{self.url('history/')}">History</a>{revision}</nav>
  </div>
</footer>
</body>
</html>
'''

    def save_page(self, route: str, rendered: str | list[str], title: str, description: str, source=None, *, lastmod="", noindex=False):
        relative = route + "index.html" if route.endswith("/") or not route else route
        path = self.output / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("w", encoding="utf-8") as stream:
            if isinstance(rendered, str):
                stream.write(rendered)
            else:
                stream.writelines(rendered)
        self.pages.append({"route": route, "file": relative, "title": title, "description": description, "canonical": self.canonical(route), "source": source, "lastmod": lastmod, "noindex": noindex})

    def build_index(self):
        categories = sorted({result.category for result in self.results})
        options = ''.join(f'<option value="{slugify(category)}">{escape(category)}</option>' for category in categories)
        counts = {status: sum(result.status == status for result in self.results) for status in STATUS_LABELS}
        rows = []
        search_entries = []
        for result in self.results:
            route = f"results/{result.slug}/"
            proof = f"results/{result.slug}/PROOF.md"
            if result.summary_blocks:
                summary, _ = self.render_blocks(result.summary_blocks, "CONTENTS.md")
            else:
                summary = f"<p>{escape(result.summary)}</p>"
            label = SCOPE_LABELS.get(result.scope)
            scope_label = f'<span class="scope-label">{label}</span>' if label else ""
            proof_link = f'<a href="{self.url(self.documents[proof].route)}">Proof</a>' if proof in self.documents else ""
            rows.append(f'''<article class="result-row" data-result="{result.slug}" data-search="{escape(result.search)}" data-category="{slugify(result.category)}" data-status="{result.status}" data-scope="{result.scope}">
  <div class="result-main">
    <div class="result-meta"><span>{escape(result.category)}</span>{scope_label}</div>
    <h2 class="result-title"><a href="{self.url(route)}">{escape(result.title)}</a></h2>
    <div class="result-summary">{summary}</div>
  </div>
  <div class="result-side"><span class="status" data-status="{result.status}">{STATUS_LABELS[result.status]}</span><div class="result-links"><a href="{self.url(route)}">Read result</a>{proof_link}</div></div>
</article>''')
            search_entries.append({"slug": result.slug, "title": result.title, "url": self.url(route), "summary": result.summary, "category": result.category, "status": result.status, "scope": result.scope, "search": result.search})
        intro = "Theorems in number theory and probability, with Lean 4 proofs and partial results on Erdős Problem 11."
        content = f'''<section class="intro" aria-labelledby="collection-title">
  <h1 id="collection-title" class="intro-title">{SITE_NAME}</h1>
  <p class="intro-description">{intro}</p>
  <p class="intro-meta">{len(self.results)} entries · {counts['full']} fully formalized · {counts['partial']} partially formalized · {counts['none']} without a Lean proof</p>
</section>
<section class="catalogue" aria-label="Research catalogue">
  <form class="catalogue-tools" role="search" method="get" action="{self.url()}">
    <div class="search-field"><label for="search">Search results</label><input type="search" id="search" name="q" placeholder="Problem, theorem or Lean declaration" autocomplete="off" aria-controls="result-list"></div>
    <div class="filter-field"><label for="category">Subject</label><select id="category" name="category"><option value="">All subjects</option>{options}</select></div>
    <div class="filter-field"><label for="lean-status">Lean status</label><select id="lean-status" name="lean"><option value="">All statuses</option><option value="full">Formalized stated result</option><option value="partial">Partial formalization</option><option value="none">Not formalized</option></select></div>
    <button id="clear-filters" class="clear-filters" type="button">Clear filters</button>
  </form>
  <noscript><style>form.catalogue-tools{{display:none}}</style><p class="collection-note">All results are listed below. Search and filters require JavaScript.</p></noscript>
  <div class="catalogue-summary"><p id="results-count" aria-live="polite">{len(self.results)} results</p><a href="{self.url('catalogue/')}">Full catalogue and sources</a></div>
  <div id="result-list" class="result-list">\x00</div>
  <div id="empty-state" class="empty-state" hidden><h2>No matching results</h2><p>Try a shorter search or clear the filters.</p></div>
</section>
<aside class="collection-note"><p><a href="{self.url('docs/lean-status/')}">What Lean verifies</a> · <a href="{self.url('docs/partial-results/')}">Partial results</a></p></aside>'''
        title = f"{SITE_NAME} | Theorems and Lean 4 proofs"

        shell = self.shell(content, title=title, description=intro, route="", source="README.md", page_class="index-page")
        head, tail = shell.split("\x00")
        self.save_page("", [head, *rows, tail], title, intro, "README.md", lastmod=self.documents["README.md"].lastmod)
        with (self.output / "search.json").open("w", encoding="utf-8") as output:
            json.dump(search_entries, output, ensure_ascii=False, separators=(",", ":"))
            output.write("\n")

    def sidebar(self, document: Document, result: Result | None, toc: list) -> str:
        sections = []
        if result:
            items = []
            prefix = f"results/{result.slug}/"
            for filename, label in [("README.md", "Result overview"), ("PROOF.md", "Proof"), ("LEAN.md", "Lean details")]:
                source = prefix + filename
                if source in self.documents:
                    current = ' aria-current="page"' if source == document.source else ""
                    items.append(f'<li><a href="{self.url(self.documents[source].route)}"{current}>{label}</a></li>')
            sections.append('<nav class="article-nav" aria-label="Result pages"><h2>Result</h2><ul>' + ''.join(items) + '</ul></nav>')
            other = [doc for doc in self.groups[result.slug] if PurePosixPath(doc.source).name not in {"README.md", "PROOF.md", "LEAN.md"}]
            if other:
                items = ''.join(f'<li><a href="{self.url(doc.route)}"{chr(32) + "aria-current=\"page\"" if doc.source == document.source else ""}>{escape(doc.title)}</a></li>' for doc in other)
                sections.append('<nav class="article-nav" aria-label="Supporting notes"><h2>Supporting notes</h2><ul>' + items + '</ul></nav>')
        if toc:
            items = ''.join(f'<li class="toc-level-{level}"><a href="#{escape(anchor)}">{escape(title)}</a></li>' for level, anchor, title in toc)
            sections.append('<nav class="page-toc" aria-label="On this page"><h2>On this page</h2><ul>' + items + '</ul></nav>')
        return '<aside class="article-sidebar">' + ''.join(sections) + '</aside>'

    def build_group(self, slug: str):
        documents = self.groups[slug]
        for document in documents:
            self.read_document(document)
        if result := self.result_map.get(slug):
            text = [clean_text(plain(doc.ast["blocks"])) for doc in documents]
            result.search = clean_text(" ".join([result.search, *text]))
        for document in documents:
            self.build_document(document)

    def build_document(self, document: Document):
        if document.source == "README.md":
            document.ast.clear()
            return
        self.read_document(document)
        parts = PurePosixPath(document.source).parts
        result = self.result_map.get(parts[1]) if parts[0] == "results" and len(parts) > 1 else None
        original_heading = next((node["c"][1][0] for node in document.ast["blocks"] if node.get("t") == "Header" and node["c"][0] == 1), "page-title")
        body, toc = self.render_blocks(document.ast["blocks"], document.source, strip_title=True)
        document.ast.clear()
        result_landing = result is not None and parts[2:] == ("README.md",)
        display_title = result.title if result_landing else document.title
        role = ""
        if result and not result_landing:
            folders = parts[2:-1]
            stem = PurePosixPath(parts[-1]).stem
            path_labels = folders if parts[-1] == "README.md" else (*folders, stem)
            role = " / ".join(label.replace("-", " ").capitalize() for label in path_labels)
            if not folders and parts[-1] == "LEAN.md":
                role = "Lean details"
        title = (f"{result.title}: {role}" if result and role else display_title) + f" | {SITE_NAME}"
        if result:
            credit_prefix = f"Proof credited to {EXTERNAL_CREDIT[result.slug].name}. " if result.slug in EXTERNAL_CREDIT else ""
            label = SCOPE_LABELS.get(result.scope)
            scope_prefix = f"{label}. " if label else ""
            role_prefix = role + ". " if role else ""
            description = excerpt(credit_prefix + scope_prefix + role_prefix + result.summary)
            parent = f'<a href="{self.url()}">All results</a><span aria-hidden="true">/</span><a href="{self.url(f"results/{result.slug}/")}">{escape(result.title)}</a>'

            status = f'<p class="article-meta"><span class="status" data-status="{result.status}">{STATUS_LABELS[result.status]}</span><a href="{self.url("docs/lean-status-written/" if result.status == "none" else "docs/lean-status/")}">Exact checked scope</a></p>'
            if result.checked_scope:
                status += f'<details class="scope-details"><summary>What Lean checks</summary><p>{escape(result.checked_scope)}</p></details>'
            note = SCOPE_NOTES.get(result.scope)
            scope = f'<p class="scope-note">{escape(note)}</p>' if note else ""
            credit = ""
            if result.slug in EXTERNAL_CREDIT:
                attribution = EXTERNAL_CREDIT[result.slug]
                detail = attribution.preparation or "This is an external contribution."
                credit = f'<p class="credit-note">Result and proof credited to <a href="{escape(attribution.url)}">{escape(attribution.name)}</a>. {escape(detail)}</p>'
        else:
            description = excerpt(f"{display_title} in {SITE_NAME}. Find source statements, Lean proofs and verification instructions.")
            parent = f'<a href="{self.url()}">All results</a><span aria-hidden="true">/</span><span>{escape(display_title)}</span>'
            status = scope = credit = ""
        content = f'''<nav class="breadcrumbs" aria-label="Breadcrumb">{parent}</nav>
<header class="article-header"><h1 id="{escape(original_heading)}">{escape(display_title)}</h1>{status}{scope}{credit}</header>
<div class="article-layout">{self.sidebar(document, result, toc)}<article class="prose">{body}</article></div>'''
        rendered = self.shell(content, title=title, description=description, route=document.route, source=document.source)
        self.save_page(document.route, rendered, title, description, document.source, lastmod=document.lastmod)

    def build_404(self):
        title = "Page not found | Open-Math"
        description = "Find a result, proof, or verification note in the Open-Math catalogue."
        content = f'<section class="intro error-page"><h1>Page not found</h1><p>This address does not match a published page.</p><p><a href="{self.url()}">Browse and search the catalogue</a></p></section>'
        self.save_page("404.html", self.shell(content, title=title, description=description, route="404.html", noindex=True), title, description, noindex=True)

    def write_sitemap(self):
        ns = "http://www.sitemaps.org/schemas/sitemap/0.9"
        ET.register_namespace("", ns)
        root = ET.Element(f"{{{ns}}}urlset")
        for page in sorted(self.pages, key=lambda page: page["route"]):
            if page["noindex"]:
                continue
            node = ET.SubElement(root, f"{{{ns}}}url")
            ET.SubElement(node, f"{{{ns}}}loc").text = page["canonical"]
            if page["lastmod"]:
                ET.SubElement(node, f"{{{ns}}}lastmod").text = page["lastmod"]
        ET.indent(root, space="  ")
        ET.ElementTree(root).write(self.output / "sitemap.xml", encoding="utf-8", xml_declaration=True)

    def build(self):
        if not shutil.which("pandoc"):
            raise RuntimeError("Pandoc 3.x is required. Install pandoc before building the site.")
        if self.output == ROOT or ROOT in self.output.parents and self.output.parts[-1] in {"results", "docs", "scripts", "site", "lean"}:
            raise ValueError("Refusing to use a source directory as the build output")
        self.output.mkdir(parents=True, exist_ok=True)

        previous_manifest = self.output / "build-manifest.json"
        if previous_manifest.exists() and json.loads(previous_manifest.read_text()).get("source_repository") != REPOSITORY:
            raise ValueError("Output belongs to a different source repository")
        if previous_manifest.exists() or (self.output / ".site-build-in-progress").exists():
            shutil.rmtree(self.output)
            self.output.mkdir(parents=True)
        elif any(self.output.iterdir()):
            raise ValueError(f"Output must be empty or contain a prior build-manifest.json: {self.output}")
        (self.output / ".site-build-in-progress").write_text("Open-Math static site build\n")
        with pandoc_pool(self.workers, *([self.cache] if self.cache else [])) as self.convert:
            self.read_sources()
            self.read_results()
            with ThreadPoolExecutor(max_workers=self.workers) as pool:
                list(pool.map(self.build_group, self.groups))
                self.build_index()
                remaining = (doc for doc in self.documents.values()
                             if not re.match(r"results/[^/]+/", doc.source))
                list(pool.map(self.build_document, remaining))
        self.build_404()
        shutil.copytree(ROOT / "site" / "assets", self.output / "assets", dirs_exist_ok=True)
        for source in sorted(self.copied_files):
            target = self.output / "files" / source
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / source, target)
        (self.output / ".nojekyll").write_text("")
        self.write_sitemap()
        manifest = {
            "source_repository": REPOSITORY,
            "source_commit": self.commit,
            "source_commit_date": self.commit_date,
            "source_dirty": self.source_dirty,
            "base_url": self.base_url,
            "math_renderer": "Pandoc native MathML",
            "results": [{"slug": result.slug, "title": result.title, "status": result.status, "scope": result.scope, "category": result.category} for result in self.results],
            "pages": sorted(self.pages, key=lambda page: page["route"]),
        }
        (self.output / "build-manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n")
        (self.output / ".site-build-in-progress").unlink()
        print(f"Built {len(self.results)} result pages and {len(self.pages)} HTML pages in {self.output}")
        print(f"Canonical site: {self.base_url}")
        print(f"Source commit: {self.commit or 'unavailable'}")


def main():
    parser = argparse.ArgumentParser(description="Build the Open-Math reading site from Markdown using Pandoc 3.x.")
    parser.add_argument("--output", type=Path, default=ROOT / "_site")
    parser.add_argument("--base-url", default=DEFAULT_URL, help="Absolute public site URL including its project path")
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 2))
    parser.add_argument("--no-cache", action="store_true", help="Convert every document again. Hosted CI always does")
    args = parser.parse_args()
    if urlsplit(args.base_url).scheme not in {"http", "https"}:
        parser.error("--base-url must be an absolute HTTP(S) URL")
    if args.workers < 1:
        parser.error("--workers must be positive")
    cache = None
    if not args.no_cache and not os.environ.get("CI"):
        cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "open-math-site"
    Builder(args.output, args.base_url, args.workers, cache).build()


if __name__ == "__main__":
    main()
