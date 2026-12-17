# A density bound for face covers and two applications to the Erdős–Sauer problem

**Javi Lopez · 17 December 2026**

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Formal statements and axioms](formal/Audit.lean) · [Public verification](https://github.com/Javilop/erdos-719-quadratic/actions/workflows/lean.yml)

This repository proves two partial results for [Erdős Problem 719](https://www.erdosproblems.com/719). For an $r$-uniform hypergraph on $n$ vertices, one can partition its edges into single edges and complete $r$-graphs on $r+1$ vertices with at most $\mathrm{ex}_r(n,K_{r+1}^{(r)})$ parts in either range below.

| Range | Lean theorem |
|---|---|
| $r\ge 3$, $n\le 2+\binom{r}{2}$ | [`Sauer.erdos_719_joint`](formal/Frontier.lean) |
| $r=5$, $n\le 14$ | [`Sauer.erdos_719_five`](formal/Extra.lean) |

The underlying [density theorem](formal/Combined.lean) applies to any family of $(r+1)$-sets. If $m$ is the maximum size of a subfamily with no repeated $r$-face, at most $r m$ faces cover all members whenever the family size is at most $(2+\binom{r}{2})m$.

### Comparison

[Martini, version 2.0.0](https://github.com/rolottr/erdos-719/tree/accf26c43bfc3c6f70736357b424d361ad45f3c0) establishes the range $n\le 4+\binom{r-1}{2}$ for $r\ge 4$ as well as separate results, including stronger cubic ranges from $r=70$. Our first threshold adds $r-3$ to that quadratic expression. For $r=20$ the threshold rises from 175 to 192. The second result covers $(5,13)$ and $(5,14)$, both outside the ranges of that revision. We make no priority claim for the earlier quadratic expression or for the size of the finite code.

We use the private-member argument following [Yu](https://zenodo.org/records/24766617), [Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/f52a94a8521f3c746e514e5f06e9d9279bb65230/docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) and Martini, including the exclusion with three marked faces. The delayed repairs and code averaging build on Martini's work. Our argument charges mixed contacts at rate one third and obtains two savings estimates for the same independent set.

### How to check

The project pins Lean and Mathlib v4.33.1. All proof modules are built from source. With Lean installed through elan, Bash, Python 3.10+ and Git, start in a clean checkout. The Mathlib cache command fetches only the dependencies of the imports used by the project.

```bash
set -euo pipefail
python3 -B ci/check.py --upstream
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean | tee ../axioms.txt
python3 -B ../ci/check.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Extra
cd ..
python3 -B ci/negative.py
```

The optional network comparison uses the [original statement](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean) and five definitions from the same commit, pinned by SHA-256. For offline comparison put the upstream files `Finite.lean` and `719.lean` in a directory and use `python3 ci/check.py --source-dir DIR`.

The two endpoint theorems use only `propext`, `Classical.choice` and `Quot.sound`. The finite computation is proved by kernel reduction. The [workflow](.github/workflows/lean.yml) checks the source hashes, rebuilds the project on a fresh runner, audits seven axiom reports, rejects four deliberately invalid test cases and replays `Extra` with its dependencies in an empty environment. The two out-of-range controls test the applicability of these theorems. They do not disprove the statements at larger orders.

### Proof map

- [Packing](formal/Packing.lean), [choices](formal/Choices.lean), [exchange](formal/Exchange.lean) and [swap](formal/Swap.lean) prove the simultaneous exchange.
- [Tickets](formal/Tickets.lean), [savings](formal/Savings.lean), [counts](formal/Counts.lean), [reserve](formal/Reserve.lean) and [allocation](formal/Allocate.lean) construct the two covers.
- [Joint](formal/Joint.lean), [ledger](formal/Ledger.lean) and [combined](formal/Combined.lean) prove the weighted inequality and density theorem.
- [Residues](formal/Residues.lean), [decomposition](formal/Decomposition.lean) and [frontier](formal/Frontier.lean) yield the first application.
- [Average](formal/Average.lean), [code on 14 points](formal/Code14.lean) and [extra](formal/Extra.lean) prove the second. Bit $i$ denotes vertex $i$. The 251 words use 1,506 distinct five-faces. The average gives $251|F|\le 3003m\le 3012m$.

### Authorship and reuse

OpenAI Codex contributed extensively to the mathematical development, computation, Lean proofs, checks and writing. See the [citation file](CITATION.cff). Original software is [MIT](LICENSE). The manuscript and original documentation are [CC BY 4.0](LICENSE-DATA). [Upstream definitions](THIRD-PARTY-NOTICES.md) retain their Apache-2.0 license.
