# Before every push

Commit, then run `cd lean && lake test`. Fix every failure and repeat. Use a research branch and independent adversarial review before merging to `main`.

Keep proofs in the existing Lean modules and independent examples in [Checks](lean/Checks.lean). Report every public theorem with `#print axioms`. Preserve the exact target, premises, provenance and boundary cases. Allow only `propext`, `Classical.choice` and `Quot.sound`.

No proof holes, unchecked evaluation, code comments, research notes or generated output. Remove superseded files and update all callers in the same change.
