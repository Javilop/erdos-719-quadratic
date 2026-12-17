# Sources and licenses

[Statement.lean](formal/Statement.lean) contains five definitions extracted from [Formal Conjectures, Finite.lean](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean). Copyright 2026 The Formal Conjectures Authors. [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The import list is adapted and unrelated definitions are omitted. The definition texts are unchanged.

The conclusions in [Frontier](formal/Frontier.lean) and [Extra](formal/Extra.lean) adapt [the statement of Problem 719](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean) by restricting its parameters. The original statements retain the attribution and license above.

The project depends on Lean and Mathlib through the pinned toolchain and Lake manifest. They and their dependencies retain their respective licenses. The bibliography and README credit the mathematical arguments used from the literature and public proof projects, including work by Yu, Davis and collaborators, and Martini. All project proofs were written for this repository.
