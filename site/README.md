# Open-Math reading site

Build the catalogue from the repository root with Python 3.12 or later, Git and Pandoc 3.x.

```sh
python3 scripts/check_readme_verification.py
python3 scripts/test_build_site.py
python3 scripts/build_site.py --base-url https://melanishrestha.github.io/Open-Math/
python3 scripts/check_site.py _site
```

For a local preview, use a separate output directory and a root URL.

```sh
python3 scripts/build_site.py --output /tmp/open-math-preview --base-url http://127.0.0.1:8000/
python3 scripts/check_site.py /tmp/open-math-preview
python3 -m http.server 8000 --bind 127.0.0.1 --directory /tmp/open-math-preview
```

The output directory must be empty or contain a previous build. Generated pages stay out of version control. Local builds cache Pandoc conversions for up to 14 days after their last use. Pass `--no-cache` to rebuild every page. CI always builds from source.

## Catalogue inputs

- [README](../README.md) gives the ranked order. [Partial results](../docs/partial-results.md) orders entries outside the ranked table.
- [CONTENTS](../CONTENTS.md) supplies titles, categories, summaries and Lean status. A bullet under the partial results heading links to a result whose landing page supplies the title and explicit Lean status.
- The first tables in [Lean status](../docs/lean-status.md) and [written results](../docs/lean-status-written.md) give the checked scope and gaps. Add each label and directory to `STATUS_LABEL_SLUGS` in [the builder](../scripts/build_site.py).
- Each result has a landing page at `results/<slug>/README.md`. Keep the slug stable when changing a title. Add alternate names and declaration names in [search aliases](search-aliases.json).

## Rendering and checks

Pandoc renders formulas as native MathML with TeX annotations. The site serves [local fonts](assets/fonts/README.md) and keeps the catalogue and proof pages readable without JavaScript. In-browser search supports quoted phrases, accent folding and links that preserve filters. Press `/` to focus search and Escape to clear it.

The build manifest records the source repository, commit, working tree state, pages and result order. The checker verifies the catalogue, search records, mathematical scope, Lean badges, page metadata, links, anchors, local assets and sitemap. The build and checker work offline.
