# Erdős Problem 11

**Lean status:** partial

Is every sufficiently large odd integer the sum of a squarefree number and a power of two? The [formal target](../../lean/Erdos11.lean) allows exponent zero. Write $T=\lfloor\log_2 n\rfloor$. Orders below are those of two modulo the prime square. A two-power cover chooses one residue per prime square for finitely many odd primes and covers every $2^i+2^j$.

| Checked result | Lean proof |
| --- | --- |
| Among all natural numbers, the densities of odd failures are at most $1/(2\cdot10^{1085})$ for one power and $10^{-7930}$ for two. | [One](../../lean/BinaryDensity.lean#L503) · [Two](../../lean/FailureDensity.lean#L393) |
| Let $\delta$ be the density of odd one-power failures among all naturals. Failures with $4\nmid n$ have density $3\delta/2$. The same density holds for failure to obtain both squarefree runs $n-2^j$ and $2^j n-1$ of any fixed positive length, allowing separate exponent progressions. | [Doubling](../../lean/BinaryDensity.lean#L257) · [Runs](../../lean/BinaryDensity.lean#L1146) |
| For orders forming a divisibility chain, a one-power cover exists exactly when the sum of their reciprocals reaches one. Applied to prime squares dividing Fermat numbers, this gives a conditional obstruction. | [Chains](../../lean/OrderChains.lean#L175) · [Fermat numbers](../../lean/OrderChains.lean#L784) |
| The sum of reciprocal orders over primes whose squares divide a Fermat number of index below 10,000 is at most $0.98172134$. Any one-power cover in which every Wieferich prime has power-of-two order needs more than $2^{9995}$ distinct Wieferich primes. | [Bound](../../lean/FermatSteps.lean#L382) · [Count](../../lean/FermatSteps.lean#L457) |
| For odd $a$ and positive $d$, odd terms $a+di$ with a representation occur on a positive lower density of indices if every Wieferich prime whose square divides $d$ has order dividing $2^{10000}$. | [Periods](../../lean/FermatSteps.lean#L12) · [Progressions](../../lean/FermatSteps.lean#L464) · [Density](../../lean/FermatSteps.lean#L111) |
| If no one-power cover exists, the reciprocal-order series converges on orders whose prime factors lie in any fixed finite set. | [Restricted series](../../lean/OrderChains.lean#L659) |
| Any two-power cover needs at least five distinct orders in one interval $[m,2m)$ from Wieferich primes above 100,000. | [Orders](../../lean/PeriodGrids.lean#L263) |
| For odd $a$ and positive $d$ dividing a product of powers of $2^{q^j}-1$ for at most four primes $q$, for each fixed grid size and exponent cutoff, the indices $i$ giving odd $a+di$ with such a grid have positive lower density. | [Grids](../../lean/PeriodGrids.lean#L464) |
| Zero density of odd failures is equivalent to the absence of a finite cover. | [Patterns](../../lean/Patterns.lean#L706) |
| A two-power cover requires at least 1,821 distinct Wieferich primes. | [Separated diagonals](../../lean/Diagonals.lean#L725) |
| For each sufficiently large odd one-power failure $n$, either at least 249 Wieferich primes above 100,000 or at least $T/1951$ primes of order above $T$ have squares dividing distinct positive differences $n-2^i$. | [One power](../../lean/Obstructions.lean#L156) |
| For each sufficiently large odd two-power failure $n$, either at least 1,821 Wieferich primes or at least $cT^{4/3}$ primes of order above $T$ have squares dividing distinct positive differences $n-2^i-2^j$. The constant $c>0$ is absolute. | [Two powers](../../lean/Obstructions.lean#L577) |
| For each sufficiently large odd two-power failure $n$, either at least 45 Wieferich primes above 100,000 or at least $T^{4/3}/49$ primes of order above $T$ have squares dividing distinct positive differences $n-2^i-2^j$. | [Witnesses](../../lean/WitnessCost.lean#L567) |
| Let $L=T-2$. For each sufficiently large odd two-power failure, at least $L/(4\lfloor\log_2 L\rfloor)$ prime gaps $q$ have the following property. Among the positive differences $n-2^{i+1}-2^{i+q+1}$ with $0\le i\lt L/64$, the squares of at least 35 Wieferich primes above 100,000 of order at most $2L$, or of at least $L/16384$ primes of order above $2L$, occur as divisors. None of these primes divides $n$. Primes may recur across gaps. | [Prime gaps](../../lean/PrimeRows.lean#L556) |
| Across prime gaps, either at least $L/(8\lfloor\log_2 L\rfloor)$ gaps have many low-order Wieferich witnesses with an aggregate order bound, or at least $L^{4/3}/(2^{64}\lfloor\log_2 L\rfloor)$ distinct primes of order above $2L$ have squares dividing distinct differences. | [Bands](../../lean/PrimeBands.lean#L776) · [Aggregate](../../lean/PrimeAggregate.lean#L795) |
| Let $4x^{60}\le T\lt 8x^{60}$ with $x$ the largest such integer and $N=\lfloor(\log_2 T)/240\rfloor-10$. For sufficiently large odd failures starting no infinite progression of failures with positive step, at least $N$ Wieferich primes or many primes of order above $x^{89}$ have squares dividing distinct differences. The latter count is at least $x^{119/2}/2$ for one power and $x^{78}/2^{21}$ for two. | [Alternatives](../../lean/GrowingCaps.lean#L473) · [Counts](../../lean/GrowingCaps.lean#L554) |
| For $N>0$ and $L\ge 2^{91N+85\lfloor\log_2 N\rfloor+1864}$, a noncover with one class per prime, fewer than $N$ Wieferich primes and ordinary orders at most $L^{89/60}$ misses at least $L/2^{N+\lfloor\log_2 N\rfloor+17}$ of the first $L$ exponents. | [Short intervals](../../lean/ShortWindows.lean#L1498) |
| With one exponent class modulo the order for each of finitely many odd primes, at most $K$ of them Wieferich, every noncover misses at least $1/(4096(K+1)2^K)$ of each period. | [Gap](../../lean/BoundedCovers.lean#L351) |
| For a minimal cover of sums of $k+1$ powers with at most $K$ Wieferich primes, the least common multiple $D$ of the orders satisfies $2^{123}D\le 2^K$, and $2^{1446}D\le 2^K$ if $k\ge 1$. | [Period bound](../../lean/CoverPeriods.lean#L615) |
| A cover of sums of $k+1$ powers requires more than $23^{k-6106}$ Wieferich primes when $k\ge6106$. | [Growth](../../lean/Covers.lean#L1836) |
| For odd $n$, a cover with common target $n$ and at most $K$ Wieferich primes exists exactly when an infinite progression of failures starts at $n$ with a positive step divisible by the squares of at most $K$ Wieferich primes. | [Residue classes](../../lean/CoverPeriods.lean#L983) |
| For each $k,K$, a finite test decides whether a cover of sums of $k+1$ powers exists with at most $K$ Wieferich primes. Its full search is impractically large. | [Decision procedure](../../lean/CoverPeriods.lean#L896) |
| A uniform positive gap for finite exponent classes exists iff for some $d>0$ and arbitrarily large $L$ there is an interval of length $L$ starting at or above $2^L$ where each odd $n$ has at least $dL$ exponents from 1 to $L$ surviving the sieve through order $L$. | [Exact quantifiers](../../lean/Sift.lean#L241) |
| An infinite progression of two-power failures with odd first term and positive step has step greater than $10^{18203}$. | [Progressions](../../lean/Diagonals.lean#L736) |
| For each $K>0$ there is a threshold $T$. In any two-power cover the Wieferich primes other than 1093 and 3511 include one of order below $T$ or more than $K\lfloor t^{1/3}\rfloor/(1+4\log t)$ of the same order $t\ge T$. | [Repeated orders](../../lean/OrderFront.lean#L1796) |
| Modulo $p^2$, $m$ points and $n$ lines $y=ax+b$ have at most $m+n+10(mn)^{2/3}$ incidences if the points and the parameter pairs each project injectively modulo $p$. | [Incidences](../../lean/PrimeIncidence.lean#L510) |
| For a nonzero target modulo $p^2$, the number $H$ of hits in two translated exponent intervals of length $s$ satisfies $H^3\le16000s^2$ when $2s$ is at most the order modulo $p$. No uniform constant works for target zero. | [Intervals](../../lean/PrimeIncidence.lean#L1071) · [Zero](../../lean/PrimeIncidence.lean#L1183) |
| Uniform bounds restrict very large square divisors in both families of shifts. | [Windows](../../lean/SquareWindows.lean#L1139) · [Power sums](../../lean/PowerSquares.lean#L1690) |
| For odds from 3 to 16,777,217 the sharp uniform exponent bound is six, or seven with positive exponents. | [Sieve](../../lean/Certificates.lean#L1505) |
| Every odd number from 7 to 33,554,433 admits two distinct positive exponents. | [Two powers](../../lean/Certificates.lean#L1553) |
| An explicit odd integer has least successful exponent 1024. | [Certificates](../../lean/Certificates.lean#L353) |
| Eventual one-power representation implies infinitely many non-Wieferich primes. | [Orders](../../lean/Orders.lean#L2160) |
| Lower bounds on the step of a progression of one-power failures. | [Covers](../../lean/Covers.lean) |

The incidence argument adapts [Lewko’s polynomial method](https://arxiv.org/abs/2609.27023v3). [Prime-field estimates](../../lean/Stepanov.lean#L710) and [lifts](../../lean/LiftSlope.lean#L1035) bound hits when the exponents repeat modulo the order at $p$.

[Prime-square witnesses](../../lean/Witnesses.lean) · [Small orders](../../lean/SmallOrders.lean) · [Residue grids](../../lean/Grids.lean) · [Stepanov bound](../../lean/Stepanov.lean#L1349) · [Moments](../../lean/Moments.lean)

`HercherBound` is an explicit hypothesis. The eventual one-power and two-power statements still require a proof or counterexample.

[Problem](https://www.erdosproblems.com/11) · [Sources](../../CONTENTS.md#primary-sources) · [Checks](../../docs/verification.md)
