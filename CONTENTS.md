# Mathematical conjectures: catalogue of results

[Home](README.md) · [Search the collection](https://github.com/melanishrestha/Open-Math/search?q=theorem&type=code) · [Verification](docs/verification.md) · [Lean status](docs/lean-status.md)

Each entry links to the proof and lists what Lean verifies. The checks are internal. No journal peer review is claimed.

## Number theory

| Result | Scope | Lean status | Evidence |
| --- | --- | --- | --- |
| [Density of failures for squarefree shifts](results/squarefree-shifts/) | For any family of shifts, the odd failures have a natural density given by inner periodic approximations. | ✅ Complete | [Lean](lean/Patterns.lean) |

## Probability

| Result | Scope | Lean status | Evidence |
| --- | --- | --- | --- |
| [Ordered local lemma for weighted scores](results/ordered-local-lemma/) | Conditional mean bounds and the local product inequalities imply a quantitative success bound. | ✅ Complete | [Lean](lean/Events.lean) |

## Partial results on open problems

- [Erdős Problem 11](results/erdos-11/). Finite covering criteria, progression bounds and exact witnesses for the squarefree summand problem.

## Primary sources

[Erdős 11](https://www.erdosproblems.com/11) · [Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/11.lean) · [Hercher, Theorem 5](https://arxiv.org/abs/2411.01964v1) · [Attribution](lean/NOTICE)
