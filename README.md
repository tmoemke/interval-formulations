# Upper and Lower Bounds for Approximate Linear Formulations of Interval Sums

**Tobias Mömke · University of Augsburg** · [ORCID](https://orcid.org/0000-0002-2509-6972)

This branch compares the size bound in Theorem 1 and the lower bound in Theorem 3 of Tobias Mömke’s companion manuscript *A Framework for Interval Sums: Dynamic Programming, Linear Formulations, and Tight Bounds*. All 749 project modules used by these proofs are included here. The [complete development](https://github.com/tmoemke/interval-formulations/tree/3c2d845adedc0b0ba33d5af5852bb3156c9b7742) also covers adaptive cuts, capacity constraints and four-tape running times.

## What the two statements say

A single linear program must work for all objectives. Fix the probability of choosing each letter at each position. The program preserves those probabilities exactly and approximates the set of attainable expected score vectors in both directions. Each query pays for its worst cut and score. We measure the resulting errors in the weighted $L_p$ norm.

Write $Q=1/\varepsilon$, $t=\min\{n,Q\}$ and $b(s)=\min\{p,\log_2(1+n/s)\}$.

| Statement | Meaning | Proof |
| --- | --- | --- |
| `IntervalSums.Palomar.upper` | Theorem 1, size bound. At most $2^{O(Q\log_2(2+\min\{b(Q),Q\}))}N^{O(1)}$ inequalities suffice. | [TheoremOne.capped_formulation](IntervalSums/TheoremOneFormulation.lean) |
| `IntervalSums.Palomar.lower` | Theorem 3. For sufficiently large $t$, some binary instances with distinct left endpoints require $2^{\Omega(t\log_2(2+b(t)))}$ inequalities. | [Lower.theorem_three](IntervalSums/Distinct.lean) |

Here $N$ bounds the numbers of positions, letters, queries, states and addresses. The upper statement allows any $Q\ge 1/\varepsilon$. The lower statement permits arbitrary affine projections and free equations. The [metadata](formalization.yaml) explains the correspondence with Section 2.

## Checking the proofs

This branch uses Lean and mathlib v4.37.0. From the repository root, run

```sh
lake exe cache get
lake build Challenge Solution
```

[Challenge.lean](Challenge.lean) specifies the model using only mathlib and leaves the two target propositions as deliberate placeholders. [Solution.lean](Solution.lean) proves both declarations from the local development without importing the challenge. Build these as separate modules. Importing both into the same environment would declare the same names twice.

[comparator.json](comparator.json) selects both theorems and permits only `propext`, `Classical.choice` and `Quot.sound`. On Linux with bubblewrap available, run `bash check-palomar.sh` to compare the exports and replay the proof. A manual GitHub Actions workflow runs the Palomar mechanical checks when selected on this branch.

Under the author’s direction, OpenAI ChatGPT and Codex helped develop the arguments, write the proofs and check the correspondence between the manuscript and the formal statements. The metadata records the review as agent-assisted.

The proof sources and scripts use the [Apache License 2.0](LICENSE). This guide is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
