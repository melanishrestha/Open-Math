# Lean formalization

The [toolchain](../lean/lean-toolchain) and [manifest](../lean/lake-manifest.json) pin Lean and Mathlib. Import each proof through [Conjectures](../lean/Conjectures.lean), register it in the [build](../lean/lakefile.lean), report every public theorem with `#print axioms` and test it in [Checks](../lean/Checks.lean).

The kernel replays the proofs without project axioms or unchecked evaluation. Permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Lean status](lean-status.md) records the scope of each claim.

[Verification](verification.md) · [Existing Lean](lean-sources.md) · [Prior art](prior-art-venues.md)
