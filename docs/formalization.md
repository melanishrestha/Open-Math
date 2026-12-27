# Formalization policy

The [reference](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/11.lean) uses natural exponents including zero. Preserve the exact eventual quantifier. The [local module](../lean/Erdos11.lean) declares that goal as a proposition. Published computations remain explicit premises of any theorem that uses them.

Build with the committed toolchain and Lake manifest. The [inventory](../tests/Inventory.lean) checks every compiled constant, including private lemmas, for its transitive axiom dependencies. Each public theorem also needs a matching printed axiom report. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Run `scripts/verify_lean.sh` for the build, fresh elaboration, kernel replay, inventory and tests.
