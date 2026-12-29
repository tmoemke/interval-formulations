# Passing loads to both children of a cut

Consider a recursion that chooses a pivot and then decides which intervals through the pivot to take. Two subproblems remain. The same choice determines the load on both of them. Each result below can be used separately. The numbers follow the companion manuscript. See the [proof guide](Proofs.md) for the other results. The Lean names are relative to `IntervalSums`.

| What is given | What to use | What the proof supplies |
| --- | --- | --- |
| A sequence of cuts and insertions that may depend on previous reports | [Adaptive.Reach.reports](IntervalSums/AdaptiveHistory.lean), Theorem 12 | Simultaneous lower and upper profiles with a shared error budget |
| A change of unit at some cuts | [AdaptiveScale.Branch.pivot](IntervalSums/AdaptiveScale.lean), Corollary 13 | An upper estimate including all earlier scales |
| A recursion with additive outputs | [Adaptive.Cap.Layout.capacity_lift](IntervalSums/AdaptiveCapLP.lean), Corollary 14 | An LP supported on derivations satisfying each capacity |
| A recursion and a graph that must agree on their entire word | [CutCommonWord.common_formulation](IntervalSums/CutWordFlow.lean), Theorem 15 | One distribution on compatible pairs. See also [Corollary 16](Counters.md) for two score families. |
| A path opening positions and a choice of intervals to serve | [MixedService.Input.real_formulation](IntervalSums/MixedReal.lean), Theorem 17 | A single LP, both inclusions and its size for arbitrary real data |
| The comparison must use the original capacities | [MixedService.Input.thin_hull](IntervalSums/ServiceCorollary.lean) and [ReportRaw.service_tapes](IntervalSums/ReportTapes.lean), Corollary 18 | A distribution preserving the path and an algorithm returning one feasible solution under the slack hypothesis |

## Theorem 12. One choice for both subproblems

Use inclusive cells. In `J = [a,b]`, open a batch with [View.openAt](IntervalSums/AdaptiveView.lean) at a pivot $j$. For each interval $[l,r]$ containing $j$, call `Batch.send` once with its binary multiplicity. The batch holds the two child states and a number `b`. This number is the upper estimate at the pivot, including the batch so far. A copy of $[j,j]$ increases it by one and leaves both children unchanged.

[Batch.coupled](IntervalSums/AdaptiveTokens.lean) assigns each copy an inner and an outer interval at insertion. [inherit_both](IntervalSums/AdaptiveHistory.lean) uses the same assignment in both children. These intervals witness the proof. Only the endpoint tree and two counts are stored. A prefix stores its right endpoint, a suffix its left endpoint. The two kinds share space in every cell.

Put $h=\lceil\log_2 n\rceil$. At every position, the **sum** of the two range widths is at most $Ch$. If the upper estimate at each pivot is at most $T$, the code of a view takes at most

$$
77(1+\lfloor T/C\rfloor)\,\mathrm{digits}(C)
$$

bits, apart from the position and interval parameters. Here $\mathrm{digits}(C)$ is the binary length of $C$. If only the true loads are bounded by $T$, substitute $T+Ch$ in the space bound. The depth of the recursion does not enter either estimate.

For the example in Section 2.3, start on $[1,8]$. At pivot 3 take one copy each of $[2,5]$ and $[1,8]$. In the right child take two copies of $[5,8]$ at pivot 7. The [tests](Checks.lean) check the reported bounds on the gap $[4,6]$ between the pivots. [Sweep.example_gap](IntervalSums/AdaptiveScaleSweep.lean) computes the true counts. For $C=1$ the compressed states give the following bounds.

| Position | Prefix lower | Prefix count | Prefix upper | Suffix lower | Suffix count | Suffix upper |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | 1 | 2 | 2 | 0 | 0 | 0 |
| 5 | 1 | 2 | 2 | 1 | 2 | 2 |
| 6 | 0 | 1 | 2 | 2 | 2 | 2 |

[Adaptive.tapes](IntervalSums/AdaptiveTapes.lean) provides separate programs for a query, a split and an insertion. All three run in polynomial time in the length of their respective input tapes. The [insertion program](IntervalSums/AdaptivePath.lean) follows a single descending path for an endpoint and handles the whole multiplicity at once.

## Corollary 13. Changing scales

At a change from $s$ to $t\ge 2s$, add the departing upper profiles and any exact contributions, then round up on the new grid. [Branch.pivot](IntervalSums/AdaptiveScale.lean) bounds the overestimate by $2t(Ch/L+2\delta)$ including the current batch. [Branch.space](IntervalSums/AdaptiveScaleCode.lean) bounds the two lists of thresholds when each carried profile is at most $Bt$.

For rational inputs [Carry.tapes](IntervalSums/AdaptiveScaleOnline.lean) covers initialization, one child transition, one pivot query and an entire branch. A transition and a query cost polynomial time in their actual inputs. The initialization and whole-branch bounds also count the $\lfloor B/\delta\rfloor$ grid levels. The online operations need only the carried lists and the current compressed state. [Carry.Request.correct](IntervalSums/AdaptiveScaleBranch.lean) relates the final answer to the original loads.

## Corollary 14. Adding capacities to a recursion

Supply a [Layout](IntervalSums/AdaptiveCapBase.lean) on the grammar. A `start` rule fixes the pivot, an `add` rule inserts an interval and a `finish` rule tests the capacity and passes the two states to the children. A list is a chain of additions. A local acyclic graph gives alternative chains, and different terminal rules can lead to different child states. These rules are the input representation counted in the size bound.

[capacity_lift](IntervalSums/AdaptiveCapLP.lean) proves that each derivation feasible with $Ch$ units to spare survives and that each surviving derivation respects every original capacity. The latter holds before taking expectations. If any $u_j<Ch$, the smaller feasible set is empty. The proof writes the smaller capacity test as load plus $Ch$ at most $u_j$, so subtraction on the natural numbers cannot turn a negative bound into zero.

For rational outputs [capacity_tapes](IntervalSums/AdaptiveCapUniform.lean) relates the sparse output to both hulls, bounds the number of inequalities and gives one four-tape program for all such inputs. [Config.standard](IntervalSums/AdaptiveCapTapes.lean) chooses the height and the maximum capacity on positions 1 through $n$.

## Theorem 17. Opening positions and serving intervals

The [pivot recursion](IntervalSums/MixedPivot.lean) can choose the leftmost open position in a block. It scans eligible requests there. The left child is closed. If the block contains no open position, the recursion still visits the closed positions to test their capacities. [MixedSelect](IntervalSums/MixedSelect.lean) identifies the resulting load with the load of the admitted requests. The [common word](IntervalSums/MixedCommon.lean) ties these decisions to the path that supplies the counts.

For a different recursion, [MixedTransfer.Realizes](IntervalSums/MixedTransfer.lean) isolates what needs to be proved. Each derivation must give an outer solution, and each inner solution must have a derivation with sufficiently small failure charge. The exact coordinates, rewards and charges refer to the same derivation. Then `Realizes.formulation` gives the two inclusions, and `Realizes.penalty` gives the objective estimates.

For the concrete problem, [Input.real_formulation](IntervalSums/MixedReal.lean) chooses the report width and bounds the size of the very LP used in both inclusions. The exact coordinates record the arcs, openings and admissions. Only the rewards incur an error. The implementation uses a dummy arc at layer zero. Its coordinates can be dropped. The capacity at zero can be set to zero and never enters a feasibility test or the maximum defining $T$.

## Corollary 18. Comparing with the original capacities

Suppose $\eta u_j\ge Ch$ for every position. Keep a given path and multiply each admission by $1-\eta$. The [interval network](IntervalSums/ServiceNetwork.lean) represents this fractional vector by a circulation. The [integral decomposition](IntervalSums/ServiceIntegral.lean) expresses it as an expectation of integral circulations. Thus each admission and its reward are retained with the same factor. [thin_hull and thin_objective](IntervalSums/ServiceCorollary.lean) give the distributional and one-objective statements, respectively.

For a single objective the algorithm maximizes the additive score $H$. Each admitted solution at the smaller capacities has a derivation with $H\ge F-3\varepsilon/4$. The returned derivation gives a feasible solution at the original capacities with $F\ge H-\varepsilon/4$. Combining the bounds gives $(1-\eta)\mathrm{OPT}-\varepsilon$. The solver never has to compute the thinning distribution.

## Construction and optimization on four tapes

The three entry points are in [ReportTapes.lean](IntervalSums/ReportTapes.lean). Each theorem gives one finite control and one exponent for the entire input family, with a bound on the space at every step. The family supplies a [polynomial-time evaluator](IntervalSums/ReportRead.lean) for the score functions on rational arguments in the unit interval. The machine constructs the reports and charges the evaluation time. The input contains no precomputed report graph, derivation or optimum.

| Entry point | Output and guarantee |
| --- | --- |
| `ReportRaw.lp_tapes` | Prints the sparse LP, with both inclusions, the size bound and the additional inclusion under the slack hypothesis. [packet_columns and polytope_eq](IntervalSums/MixedEncoding.lean) identify the printed coefficients and projection. Absent entries have coefficient zero. |
| `ReportRaw.objective_tapes` | Prints the additive recursion, including the two objective inequalities and the bound of $2n+m$ rules per derivation. |
| `ReportRaw.service_tapes` | Solves the recursion and returns [arc, opening and request identifiers](IntervalSums/ServiceDPGoal.lean), or certifies infeasibility. The guarantee holds for every admissible $\eta$ without supplying $\eta$ on the tape. |

Write $Q=1/\varepsilon$ and let $\mathcal L$ be the length of the encoded input. The [time estimates](IntervalSums/ReportRate.lean) have the form

$$
2^{O((1+T/C)\log_2(2C))}\,
\mathcal L^{O(Q t)} .
$$

For the LP, $t=\min\{\lceil p\rceil\log_2(2Q),\log_2\mathcal L\}$ up to a constant factor. At infinity use the second term. [The choice of report width](IntervalSums/ReportRateChoice.lean) is made before converting a finite order to unary. The two objective programs use $t=\log_2(2Q)$. The [row count](IntervalSums/ReportRateRows.lean) uses the combinatorial size $N$ in place of $\mathcal L$. The [machine guide](Machine.md) describes the tape semantics.
