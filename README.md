# Open-Math

## Erdős 11 in Lean 4

**Open.** Does every sufficiently large odd integer equal a squarefree integer plus a power of two?

Lean 4.36.0 and Mathlib v4.36.0 are pinned in [lean/](lean/). The statement comes from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/11.lean) under [Apache 2.0](lean/LICENSE-Apache-2.0).

- [Open statement](lean/Erdos11.lean) · [Finite covers](lean/Cover.lean) · [Order bounds](lean/OrderCount.lean) · [Certificates](lean/Certificate.lean)
- [Prime-square witnesses](lean/Kernel.lean) · [Natural density](lean/Natural.lean) · [Simultaneous blocks](lean/JointLate.lean)
- [Binary covers](lean/WordCover.lean) · [Entropy](lean/Entropy.lean) · [Deletions](lean/Deletion.lean)
- [Pair moments](lean/PairMoment.lean) · [Three-edge walks](lean/ThreeWalk.lean) · [Even moments](lean/Restriction.lean) · [Common neighbours](lean/Common.lean)

## Check the proofs

With Elan, Git, Bash and Python 3.11 or later, run the following from the repository root.

```sh
python3 -m unittest discover -s scripts
scripts/verify_lean.sh
```

The verifier builds the pinned project, rechecks each module with warnings as errors, replays it with `leanchecker`, audits transitive axiom dependencies and runs the [independent probes](tests/). The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

The open question is a definition. Results taking `HercherBound` as an input are conditional. No code here proves the full one-power or two-power conjecture.
