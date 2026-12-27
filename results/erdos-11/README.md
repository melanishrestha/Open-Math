# Erdős Problem 11

**Lean status:** partial

Is every sufficiently large odd integer the sum of a squarefree number and a power of two? The [formal target](../../lean/Erdos11.lean) allows exponent zero.

| Checked result | Lean proof |
| --- | --- |
| Zero density of odd failures is equivalent to the absence of a finite cover. | [Patterns](../../lean/Patterns.lean#L706) |
| A two-power cover requires at least 604 distinct Wieferich primes. | [Stepanov](../../lean/Stepanov.lean#L1312) |
| For odds from 3 to 16,777,217 the sharp uniform exponent bound is six, or seven with positive exponents. | [Sieve](../../lean/Certificates.lean#L1505) |
| Every odd number from 7 to 33,554,433 admits two distinct positive exponents. | [Two powers](../../lean/Certificates.lean#L1553) |
| An explicit odd integer has least successful exponent 1024. | [Certificates](../../lean/Certificates.lean#L353) |
| Eventual one-power representation implies infinitely many non-Wieferich primes. | [Orders](../../lean/Orders.lean#L2155) |
| A progression of failures restricts its step. | [Covers](../../lean/Covers.lean) |

[Prime-square witnesses](../../lean/Witnesses.lean) · [Small orders](../../lean/SmallOrders.lean) · [Residue grids](../../lean/Grids.lean) · [Moments](../../lean/Moments.lean)

`HercherBound` is an explicit hypothesis. The eventual one-power and two-power statements still require a proof or counterexample.

[Problem](https://www.erdosproblems.com/11) · [Sources](../../CONTENTS.md#primary-sources) · [Checks](../../docs/verification.md)
