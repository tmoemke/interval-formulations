# A Framework for Interval Sums: Dynamic Programming, Linear Formulations, and Tight Bounds

**Tobias Mömke · University of Augsburg** · [ORCID](https://orcid.org/0000-0002-2509-6972)

[Proof guide](Proofs.md) · [Several counts](Counters.md) · [Adaptive cuts and capacities](Adaptive.md) · [Bit machines](Machine.md)

This Lean 4 library formalizes a framework for interval sums in dynamic programs and linear formulations. It includes the constructions, matching size bounds for interval scores and running-time proofs on four-tape machines.

Suppose an interval with demand $d$ earns $\min(1,k/d)$ when it contains $k$ selected positions. Given the probability of selecting each position, which vectors of expected rewards can a common distribution realize?

We approximate this joint convex hull by a single LP. The LP preserves the original marginals exactly, so we can impose linear constraints on them and use the same formulation for several signed objectives. In general a path in a layered graph gives nonnegative contributions. A score can depend on the normalized, truncated sums on both sides of any cut. We assign each interval query a strictly positive weight, with the weights summing to one. For each query we take the largest absolute error over its cuts and scores. We measure the resulting errors in the weighted $L_p$ norm across queries, for any $1\le p\le\infty$.

The reverse question arises when we select intervals. How many of them cover a given position? At a cut, an interval through the pivot contributes to both children. Theorem 12 updates the two states together. Corollary 14 uses them to impose capacities on every derivation of a recursion. Theorem 17 combines both directions in one formulation. The [guide to adaptive cuts](Adaptive.md) explains where to start for each task.

## Using the results

The table uses the numbering of the separate companion manuscript. All Lean names are relative to `IntervalSums`. To inspect the main statements after building, use the following imports and commands in a Lean file at the project root.

```lean
import IntervalSums
open IntervalSums

#check TheoremOne.capped_formulation
#check Adaptive.Reach.reports
#check Adaptive.Cap.Layout.capacity_lift
#check MixedService.Input.real_formulation
#check ReportRaw.service_tapes
```

| Result | Main Lean entry points |
| --- | --- |
| Theorem 1, common formulation | [TheoremOne.capped_formulation](IntervalSums/TheoremOneFormulation.lean), [Machine.GramLP.rawTapes](IntervalSums/MachineGramFull.lean) for the rational matrix and tape time |
| Theorem 2, additional constraints and objectives | [Mixed.Approx.reuse](IntervalSums/Reuse.lean) and [the exact dual norm](IntervalSums/Duality.lean) |
| Theorem 3, lower bound for distinct intervals | [Lower.theorem_three](IntervalSums/Distinct.lean) and [JointLP.lower_distinct](IntervalSums/JointLower.lean) |
| Theorem 4, deterministic solver | [Compact.compact_dp](IntervalSums/Compact.lean) and [Machine.ScalarRaw.solveTapes](IntervalSums/MachineScalarSolve.lean) |
| Corollary 5, arbitrary lengths | [Corollary.arbitrary_length_formulation](IntervalSums/CorollaryFormulation.lean) and [Lower.arbitrary_length](IntervalSums/Length.lean) |
| Corollary 6, prescribed endpoints | [Corollary.capped_endpoints_formulation](IntervalSums/CorollaryFormulation.lean), [Machine.GramLP.Endpoint.prescribed](IntervalSums/MachineEndTapes.lean) and [Lower.Endpoints.prescribed_distinct](IntervalSums/EndpointLower.lean) |
| Theorem 7, lists of counters | [CutLists.counter_lists](IntervalSums/CutLists.lean) proves the list length and the price bound for failed tests. [Machine.Words.Lists.Input.tapes_width](IntervalSums/MachineWordsWidth.lean) also bounds the index length and enumeration time. |
| Corollary 8, changes of decision | [CutStreams.simultaneous](IntervalSums/CutStreams.lean) charges each query for the streams it uses. [CutStable.every_history](IntervalSums/CutStable.lean) bounds changes for every choice of entries. |
| Theorem 9, width at a single cut | [CutCounterLower.counter_width_real_log and counter_width_uniform_log](IntervalSums/CutCounterLower.lean) give the lower bound for capped counts for all $1\le p\le\infty$. |
| Corollary 10, relative estimates | [CutRelative](IntervalSums/CutRelative.lean) proves the simultaneous and distributional bounds for ordinary counts in one stream. |
| Theorem 11, several counts at a cut | [CutGraph.compact and compact_uniform](IntervalSums/CutArcLP.lean) prove the two inclusions for the arc LP. [CutConstruct.Problem.correct and none_iff](IntervalSums/CutConstruct.lean) verify rational table construction, signed optimization and infeasibility detection. |
| Theorem 12, two-sided counts at adaptive cuts | [Adaptive.Reach.reports](IntervalSums/AdaptiveHistory.lean) and [Adaptive.tapes](IntervalSums/AdaptiveTapes.lean) give the shared error, state length and update time. |
| Corollary 13, changing scales | [AdaptiveScale.Branch.pivot](IntervalSums/AdaptiveScale.lean) bounds the accumulated error. [Carry.tapes](IntervalSums/AdaptiveScaleOnline.lean) handles the online operations. |
| Corollary 14, capacity constraints | [Adaptive.Cap.Layout.capacity_lift](IntervalSums/AdaptiveCapLP.lean) and [capacity_tapes](IntervalSums/AdaptiveCapUniform.lean) give the lift and the sparse rational construction. |
| Theorem 15, a common word | [CutCommonWord](IntervalSums/CutCommonWord.lean) bounds the product of a recursion and a graph. [CutCommonWord.common_formulation](IntervalSums/CutWordFlow.lean) identifies its feasible outputs with expectations under one law on compatible pairs. |
| Corollary 16, scalar and vector scores on one path | [CutJoint.joint and joint_uniform](IntervalSums/CutJoint.lean) apply Theorem 1 to the expanded graph. [CutJoint.signed](IntervalSums/CutJointSolve.lean) applies the scalar dynamic program with local vector rewards. |
| Theorem 17, both directions of the incidence matrix | [MixedService.Input.real_formulation](IntervalSums/MixedReal.lean) gives both inclusions and the size. [ReportRaw.lp_tapes and objective_tapes](IntervalSums/ReportTapes.lean) construct the LP and the one-objective recursion. |
| Corollary 18, original capacities | [MixedService.Input.thin_hull](IntervalSums/ServiceCorollary.lean) preserves the path. [ReportRaw.service_tapes](IntervalSums/ReportTapes.lean) recovers a feasible solution under the stated slack condition or detects infeasibility. |

[GramLP.rawTapes](IntervalSums/MachineGramFull.lean) and [ScalarRaw.solveTapes](IntervalSums/MachineScalarSolve.lean) prove the four-tape bounds for Theorems 1 and 4 from the original rational inputs. Both include the time of the supplied polynomial-time score evaluator. [GramLP.Endpoint.tapes](IntervalSums/MachineEndTapes.lean) proves the sharper size and running time of Corollary 6. The machine counts distinct endpoints at each height from the input queries.

## What is proved

### Lower bounds

Lean proves **Theorem 3** for unrestricted binary words and all $1\le p\le\infty$. Write $t=\min\{n,1/\varepsilon\}$. There are absolute constants $c,t_0>0$ such that for every $t\ge t_0$ some instance with at most $n$ equally weighted clipped interval counts requires at least

$$
2^{c t\log_2(2+\min\{p,\log_2(1+n/t)\})}
$$

inequalities in any LP lift with the required two-sided accuracy. The statement [Lower.theorem_three](IntervalSums/Distinct.lean) quantifies over the formulation after the instance is fixed. The left endpoints can even be chosen pairwise distinct. Insert one zero position per query, order ties by query index and start each interval at its own insertion. Fixing the inserted marginals to zero recovers the original instance and costs no inequalities.

The lower bounds in **Corollaries 5 and 6** also check. They cover arbitrary fixed polynomial factors in the length and any prescribed set of endpoints, respectively.

Lean proves **Theorem 2** for every weighted real exponent $1\le p\le\infty$, including both endpoints. It also checks the exact dual norm.

### Upper bounds

[TheoremOne.capped_formulation](IntervalSums/TheoremOneFormulation.lean) proves both inclusions and the size bound in **Theorem 1** for arbitrary lengths, alphabets and automata, and every $1\le p\le\infty$. The query weights satisfy $\mu_i>0$ for every query $i$ and $\sum_i\mu_i=1$. Write $Q=1/\varepsilon$ and $\beta=\min\{p,\log_2(1+n/Q)\}$. One [matrix formulation](IntervalSums/JointLPDefinition.lean), fixed before the objective, uses at most

$$
2^{C Q\log_2(2+\min\{\beta,Q\})}N^C
$$

inequalities for an absolute constant $C$. Here $N$ can be any common upper bound on the number of positions, letters, queries, states and addresses. Each auxiliary variable has one nonnegativity inequality. There is at most one more equation than the total number of auxiliary and output coordinates.

Both branches in Lean use the same sampling argument. The paper gives a separate proof for uniform error.

* For $\beta\le\sqrt{Q}$, [TheoremOne.small](IntervalSums/TheoremOne.lean) stores the two endpoint cells in each header.
* For $\beta>\sqrt{Q}$, [TheoremOne.uniform](IntervalSums/TheoremOneFormulation.lean) gives a bound of $2^{O(Q\log_2(2Q))}N^{O(1)}$. A fixed table of comparison results supplies the endpoint tests. The proof can choose the tests after seeing the objective.

[CorollaryFormulation](IntervalSums/CorollaryFormulation.lean) gives the upper bounds in **Corollaries 5 and 6**, including the refinements for prescribed endpoints and for a bound on the number of queries. [JointLP.formulation](IntervalSums/JointLower.lean) connects this matrix model to the lower bounds.

The [proof guide](Proofs.md#theorem-1-for-long-words) explains the construction. It also covers two simpler estimates, the [exact grid for short words](IntervalSums/ShortBound.lean) and the [weighted bound for all lengths](IntervalSums/AddressBound.lean).

### Several counts at a cut

Theorem 7 gives lists that can be fixed before we know which events occur. Corollary 8 bounds how often a decision based on several counters can change. If each query uses at most two streams, the total price of failed tests is at most $2\rho\sum_i\omega_i$ for a suitable choice of entries, regardless of the total number of streams. Theorem 9 and Corollary 10 concern states from which we can read individual answers. Theorem 3 applies to arbitrary LP lifts.

Theorem 11 allows a score to depend jointly on several integer counts, each with its own scale. For fixed dimension, accuracy and finite $p$, the formulation has polynomial size when the contributions are polynomially bounded. Theorem 15 combines an ordered recursion and a graph spelling the same word. Corollary 16 combines scalar and vector scores under a common distribution on paths. The [counter proof guide](Counters.md) connects the path and flow results to their construction bounds.

### Rational construction for one sum

[Closed.printLP](IntervalSums/GramComplete.lean) constructs one rational matrix from the input tables before the objective is known. [Closed.printLP_formulation](IntervalSums/GramVerified.lean) proves both score inclusions, exact preservation of letter marginals and the size bound for this matrix. No bit budget or runtime assumption on the score oracle enters this statement. The theorem covers $n\ge 2$, rational $0<\varepsilon\le 1$, positive normalized rational masses and $p$ equal to one, a rational number greater than one or infinity.

The delicate direction starts with a feasible matrix point. Its coefficients on legal derivations can have either sign. [GramGeoEstimate](IntervalSums/GramGeoEstimate.lean) proves a comparison for every signed objective, and [GramGeoPackets](IntervalSums/GramGeoPackets.lean) applies it to both endpoint representations. The [proof guide](Proofs.md#the-printed-rational-matrix) explains why the sampling law can depend on the objective.

[Closed.printLP_construction](IntervalSums/GramConstruction.lean) adds the charge for generating the grammar and reader tables and accessing their entries. It uses the project's polynomial cost model for the basic operations and the stated score oracle. The input length includes the masses and the finite exponent. The time bound concerns the explicit operation counters. It does not bound the evaluation time of the Lean compiler or implement the primitive operations on a Turing machine.

### Dynamic programming

[Compact.compact_dp](IntervalSums/Compact.lean) constructs the finite transition system of **Theorem 4**. The solver detects infeasibility. Otherwise, for signed letter and score coefficients $c,w$, its witness determines an accepted word $x$ satisfying

$$
f(x) \ge f(y)-\varepsilon\sum_d |w_d|
\qquad\text{for every accepted word }y,
$$

where $f$ is the objective with coefficients $c,w$. The result covers arbitrary nonnegative real contributions, positive real scales, finite alphabets and address sets, layered acceptance constraints and scores that are 1-Lipschitz on the unit square in the maximum norm.

[Independence](IntervalSums/Independence.lean) proves that changing the scores, the letter costs or the signs of the address weights preserves the transition system up to relabeling. [CompactSize](IntervalSums/CompactSize.lean) bounds the number of tuple visits and the size of the fixed-weight LP by $2^{O(1/\varepsilon)}N^{O(1)}$.

For rational inputs, [Data.correct](IntervalSums/RationalDP.lean) verifies the executable solver from the input tables to the returned word. [Data.arithmetic_time](IntervalSums/RationalTime.lean) bounds the operation allowance and [Data.bit_time](IntervalSums/RationalBitTime.lean) bounds the charge under polynomial costs for arithmetic, table access and score evaluation. For execution, [Data.cached](IntervalSums/EnumerateCached.lean) shares a single prepared scale table. [Data.cached_bit_time](IntervalSums/EnumerateBitTime.lean) proves its guarantee in the same model. [Proofs.md](Proofs.md) maps the Lean theorems to the manuscript.

### Bit machines

[Machine.md](Machine.md) describes the finite controls, tape semantics and bounds. Names in this subsection are relative to the machine namespace.
[ReaderData.Universal.formulation](IntervalSums/MachineReaderLP.lean) constructs the
Gram matrix and prints the equations from a grammar and its individual readers.
[ScalarRaw.solveTapes](IntervalSums/MachineScalarSolve.lean) proves the
$2^{O(1/\varepsilon)}\mathcal{L}^{O(1)}$ time bound of
Theorem 4 on the full input. It also recovers the word and detects
infeasibility. The output agrees with the cached solver.

[Words.Lists.Input.tapes](IntervalSums/MachineWordsLists.lean) proves Theorem 7
on tape. [Words.Signed.rawTapes](IntervalSums/MachineDyadicSolve.lean) proves the
signed optimization bound of Theorem 11 from the original graph and query data.
Both the time for a supplied polynomial-time score evaluator and the recovery of
a path in the original graph are included.
[VectorLP.namedTapes](IntervalSums/MachineVectorNamedTapes.lean) prints the sparse LP
of Theorem 11 for all exponents, with bounds on the number of rows and
the running time from the original graph and query data.
[Joint.tapes](IntervalSums/MachineJointSolve.lean) proves the signed
optimization part of Corollary 16 from the original inputs, including
the projection to original arc names.

[JointLP.rationalTapes](IntervalSums/MachineJointLPRationalFull.lean) constructs the LP for both score families on the same expanded graph, reading both exponents from the input.

## Reproduce the checks

With Lean installed through elan, run the following commands at the repository root.

```sh
lake exe cache get IntervalSums.lean Challenge.lean Solution.lean
lake build
lake env lean Checks.lean
```

The project pins Lean and mathlib to v4.37.0. The only direct mathematical dependency is [mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.37.0), which uses the Apache 2.0 license. [Checks.lean](Checks.lean) inspects the axiom dependencies of the project's theorem declarations and tests examples with tied marks, negative costs, an infeasible transition, binary multiplicities and the two-pivot example in Section 2.3.

## Palomar

The same project provides the [independent statements](Challenge.lean) and [their proofs](Solution.lean). The [comparison](comparator.json) checks two results.

| Declaration | Scope |
| --- | --- |
| `IntervalSums.Palomar.upper` | Theorem 1, the size of the joint formulation with exact letter marginals |
| `IntervalSums.Palomar.lower` | Theorem 3, the lower bound for binary instances with distinct left endpoints |

Both proofs use the library built above. The full library also contains the adaptive cuts, capacity constraints and four-tape running times. These results lie outside the two statements selected for comparison. The [metadata](formalization.yaml) gives the precise hypotheses.

To build the comparison, run `lake build Challenge Solution`. The two modules declare the same names in separate environments. The Challenge uses only mathlib and leaves two proof placeholders. The Solution imports the library and proves both statements independently of the Challenge. The default `lake build` builds the library and Solution.

On Linux with bubblewrap available, run [`bash check-palomar.sh`](check-palomar.sh) from the repository root. Set `RUN_NANODA=1` for the additional NanoDa replay. The [manual preflight](.github/workflows/palomar-preflight.yml) runs on `main`.

## Citation and reuse

The [citation file](CITATION.cff) records version 1.0.0 of the Lean formalization. Please cite the version or commit you checked.

This project is licensed under the [Apache License 2.0](LICENSE). The [notices](NOTICE) describe reuse from the WTAP project.

I used OpenAI ChatGPT and Codex extensively to develop and check the mathematical arguments and to construct, document and test the Lean formalization.
