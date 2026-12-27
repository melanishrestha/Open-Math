# Erdős Problem 11

**Lean status:** partial

Is every sufficiently large odd integer the sum of a squarefree number and a power of two? The [formal target](../../lean/Erdos11.lean) allows exponent zero.

| Checked result | Lean proof |
| --- | --- |
| Zero density of odd failures is equivalent to the absence of a finite cover. | [Patterns](../../lean/Patterns.lean#L706) |
| A two-power cover requires at least 415 distinct Wieferich primes. | [Pairs](../../lean/Pairs.lean#L706) |
| An explicit odd integer has least successful exponent 1024. | [Certificates](../../lean/Certificates.lean#L353) |
| Eventual one-power representation implies infinitely many non-Wieferich primes. | [Orders](../../lean/Orders.lean#L2155) |
| A progression of failures restricts its step. | [Covers](../../lean/Covers.lean) |

[Prime-square witnesses](../../lean/Witnesses.lean) · [Small orders](../../lean/SmallOrders.lean) · [Residue grids](../../lean/Grids.lean) · [Moments](../../lean/Moments.lean)

`HercherBound` is an explicit hypothesis. The eventual one-power and two-power statements still require a proof or counterexample.

[Problem](https://www.erdosproblems.com/11) · [Sources](../../CONTENTS.md#primary-sources) · [Checks](../../docs/verification.md)
