# Lean contributions

Work on focused research branches. Promote a change to main through a reviewed pull request. State each theorem's scope, including any external assumptions. Keep conjectures as definitions until proved. Separate the original statement from stronger versions and finite tests.

Use the [pinned Lean project](lean/) and [verification policy](docs/formalization.md). Add an independent probe in [tests/](tests/) when a statement or a boundary case needs one. Have a separate reviewer check the mathematical translation and the compiled dependencies. Run both commands in [the README](README.md) before promotion. Keep caches, local logs and build products out of Git.

No proof holes, new axioms, unchecked evaluation or assumptions of the target. Keep this repository focused on checked Lean code.
