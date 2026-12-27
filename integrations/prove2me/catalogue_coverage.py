import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from build_site import Builder, DEFAULT_URL, REPOSITORY


def catalogue_coverage(builder, inventory):
    catalogue = {result.slug for result in builder.results}
    mapped = defaultdict(list)
    separate = []
    if inventory.get("schema_version") != 1:
        raise ValueError("Unsupported inventory schema")
    identifiers = set()
    declarations = set()
    goals = (HERE.parent / "mission-proofs/Goals.lean").read_text()
    for row in inventory["results"]:
        key, name = row["id"], row["declaration"]
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", key) or key in identifiers:
            raise ValueError(f"Invalid or repeated inventory record {key}")
        if name in declarations or name.split(".")[-1] not in goals:
            raise ValueError(f"Missing or repeated goal {name}")
        identifiers.add(key)
        declarations.add(name)
        prefix = f"{REPOSITORY}/blob/main/lean/"
        module = row["formalization"].removeprefix(prefix)
        if not re.fullmatch(r"\w+\.lean", module) or row["formalization"] != prefix + module:
            raise ValueError(f"Invalid Lean source for {key}")
        source = (HERE.parents[1] / "lean" / module).read_text()
        if row["status"] == "lean_complete":
            if row.get("proof") != row["formalization"] or f"#print axioms {name}" not in goals:
                raise ValueError(f"Missing proof for {key}")
            if not re.search(rf"^#print axioms (?:{re.escape(name)}|{re.escape(name.split('.')[-1])})$", source, re.M):
                raise ValueError(f"Unreported proof for {key}")
        elif row["status"] != "open" or "proof" in row or f"def {name.split('.')[-1]} : Prop" not in source:
            raise ValueError(f"Invalid target for {key}")
        slugs = row.get("catalogue", [])
        if len(slugs) != len(set(slugs)) or not set(slugs) <= catalogue:
            raise ValueError(f"{row['id']}: invalid catalogue links {slugs}")
        for slug in slugs:
            mapped[slug].append(row)
        if not slugs:
            separate.append(row)

    ranks = {slug: rank for rank, slug, _ in builder.readme_result_entries()}
    results = []
    for result in builder.results:
        if not mapped[result.slug] or any(r["title"] != result.title or
              (r["status"] == "lean_complete") != (result.status == "full") or
              (r["status"] == "open" and result.scope != "partial") for r in mapped[result.slug]):
            raise ValueError(f"Inventory mismatch for {result.slug}")
        source = f"{REPOSITORY}/blob/{builder.commit}/results/{result.slug}/README.md"
        results.append({
            "slug": result.slug,
            "title": result.title,
            "source": source,
            "rank": ranks.get(result.slug),
            "scope": result.scope,
            "summary": result.summary,
            "lean_status": result.status,
            "lean_checked_scope": result.checked_scope,
            "inventory": mapped[result.slug],
        })
    return {
        "source_commit": builder.commit,
        "source_dirty": builder.source_dirty,
        "results": results,
        "other_inventory": separate,
    }


def main():
    parser = argparse.ArgumentParser(description="Check the catalogue against the local mission inventory.")
    parser.add_argument("--json", action="store_true", help="print the complete coverage report")
    args = parser.parse_args()
    builder = Builder(HERE, DEFAULT_URL, workers=6)
    builder.read_sources()
    builder.read_results()
    inventory = json.loads((HERE / "inventory.json").read_text(encoding="utf-8"))
    report = catalogue_coverage(builder, inventory)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    results = report["results"]
    counts = Counter(row["scope"] for row in results)
    linked = sum(bool(row["inventory"]) for row in results)
    packaged = sum(
        any("mission" in target and target["status"] != "open" for target in row["inventory"])
        for row in results
    )
    print(f"{len(results)} catalogue entries at {report['source_commit']}")
    print(", ".join(f"{count} {scope}" for scope, count in sorted(counts.items())))
    print(f"{linked} have an inventory record. {packaged} have a mission.")
    print(f"{len(report['other_inventory'])} inventory records have no linked catalogue entry.")


if __name__ == "__main__":
    main()
