# Open-Math

[Erdős 11](lean/Erdos11.lean) asks whether every sufficiently large odd integer is a sum of a squarefree integer and a power of two.

[Checks](lean/Checks.lean) · [History](https://github.com/melanishrestha/Open-Math/commits/main/) · [Contribute](AGENTS.md)

| Result | Lean verification | Result | Lean verification |
| :--- | :---: | :--- | :---: |
| [One-power cover bounds](lean/Covers.lean) | ✅ | [Two-power grids in progressions](lean/Pairs.lean) | ✅ |
| [Squarefree shift patterns](lean/Patterns.lean) | ✅ | [First successful exponent 1024](lean/Certificates.lean) | ✅ |
| [Prime-square witnesses](lean/Witnesses.lean) | ✅ | [Ordered local lemma](lean/Events.lean) | ✅ |
| [Residue graph overlaps](lean/Grids.lean) | ✅ | [Fourier moment bounds](lean/Moments.lean) | ✅ |
| [Order bounds assuming Erdős 11](lean/Orders.lean) | ✅ | [Granville–Soundararajan implication](lean/Orders.lean) | ✅ |

The checks cover the linked theorems. Both eventual representation conjectures remain unproved. `HercherBound` is an explicit hypothesis.

```sh
cd lean && lake test
```
