# Verification

Use Python 3.12+, Pandoc 3.x, a signed-in `gh` and Elan. Run from the repository root in a clean clone with `origin/main` fetched.

```sh
python3 -m pip install -r requirements.txt
scripts/verify_lean.sh
python3 scripts/preflight.py
```

The [Lean driver](../lean/lakefile.lean) builds the [proofs](../lean/Conjectures.lean) and [tests](../lean/Checks.lean). The [audit](../lean/Audit.lean) replays the declarations and checks dependencies. [Preflight](../scripts/preflight.py) checks committed documentation, rendered math, badges, [mission coverage](../integrations/prove2me/) and the [site](../site/README.md).

## Contributing

Check [existing work](https://github.com/melanishrestha/Open-Math/pulls?q=is%3Apr), use `research` for the active campaign and submit a focused review branch. Include the exact claim, source and boundary tests. Follow [AGENTS.md](../AGENTS.md). Run the same commands locally or in a cloud workspace.

[Formalization](formalization.md) · [Catalogue](../CONTENTS.md) · [Contributors](CONTRIBUTORS.md)
