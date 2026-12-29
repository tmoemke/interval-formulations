# Counter lists, several counts and a common word

The first group of results describes how to reuse counts at successive cuts. The second combines a recursion and a graph spelling the same word. The numbers follow Sections 2.2, 2.4.1 and 2.4.2 of the companion manuscript, with proofs in Sections 9 and 11. See the [proof guide](Proofs.md) for the full development and [Adaptive.md](Adaptive.md) for two-sided cuts and capacities. Names below are relative to `IntervalSums`.

## Which result to use

| Task | Entry point | Scope checked in Lean |
| --- | --- | --- |
| Bound the price of failed tests | [CutLists.counter_lists](IntervalSums/CutLists.lean) | Theorem 7 with the exact number of candidate strings and arbitrary nonnegative prices |
| Let a step carry several units | [CutStrideLists.all_strides](IntervalSums/CutStrideLists.lean) | One family of lists supports every admissible prefix and every divisibility chain of strides |
| Bound changes of a decision | [CutStreams.simultaneous](IntervalSums/CutStreams.lean) and [CutStable.every_history](IntervalSums/CutStable.lean) | Corollary 8 for a separate set of streams per query |
| Bound the number of states needed to read counts | [CutCounterLower](IntervalSums/CutCounterLower.lean) and [CutRelative](IntervalSums/CutRelative.lean) | Theorem 9 for capped counts and Corollary 10 for relative estimates, including $p=\infty$ |
| Approximate joint scores | [CutGraph.compact and compact_uniform](IntervalSums/CutArcLP.lean) | Both arc formulations of Theorem 11 with explicit index lengths and a row bound |
| Optimize a signed objective | [CutConstruct.Problem.correct and none_iff](IntervalSums/CutConstruct.lean) | Generate tables, solve the signed problem on rational inputs, and detect infeasibility |
| Match an ordered recursion to a path | [CutCommonWord.common_formulation](IntervalSums/CutWordFlow.lean) | Theorem 15 for all additive outputs under one distribution on compatible pairs |
| Combine scalar and vector scores | [CutJoint.joint and joint_uniform](IntervalSums/CutJoint.lean) and [CutJoint.signed](IntervalSums/CutJointSolve.lean) | Both inclusions and the signed objective in Corollary 16 |

## Theorem 7. Lists of counters

An interval $(a,b]$ starts at position $a+1$. The cut after step $j$ includes step $j$ on the left. The two endpoint equalities and each forward and backward update are separate tests. For example, write $p_j$ for the true prefix count and $x_j$ for the proposed value. With cap 3, the [forward test](IntervalSums/CutCounters.lean) checks $x_0=0$ and $x_{j+1}=\min\{3,x_j+p_{j+1}-p_j\}$ at every step. The example in Section 2.2 illustrates why the distinction between readings and updates matters.

| Sequence at cuts 0 through 6 | Erroneous readings | Failed updates |
| --- | --- | --- |
| True counts $0,1,1,1,2,2,3$ | 0 | 0 |
| First proposal $0,1,2,2,3,3,3$ | 4 | 1 |
| Second proposal $0,1,2,1,3,2,3$ | 2 | 4 |

The first proposal makes one premature increment and then obeys the update rule. The second proposal is correct more often, yet fails four updates. [Checks.lean](Checks.lean) verifies both failure counts.

For $m>0$ queries, levels $0,\ldots,h$ and caps $1\le K_t\le K$, choose $k=\lceil 24K/\rho\rceil$. Lean proves that each list has length $2^B$, counting duplicates, with

$$
B=2K\left(\lfloor\log_2(2m)\rfloor+h+
(h+1)(\lfloor\log_2(2k+2)\rfloor+2)\right).
$$

The [integer calculation](IntervalSums/CutMass.lean) uses units of $1/(k2^h)$. This allows every positive integer $k$ with $24K/k\le\rho$. The reciprocal power of two in the paper is another valid choice. After fixing the lists, every nested event sequence admits one choice per cut satisfying $\sum_i\omega_i E_i\le\rho\sum_i\omega_i$. The quantifier order, cap bound on every candidate, and both directions are explicit in [ListGuarantee](IntervalSums/CutLists.lean).

1. [CutLifetime](IntervalSums/CutLifetime.lean) locates the event of each ordinal and proves its lifetime. [CutCode](IntervalSums/CutCode.lean) packs differences and offsets into bit strings and decodes the thresholds. [CutEntry](IntervalSums/CutEntry.lean) proves membership of the proposed pair in the list independently of all other cuts.
2. [CutOrdinal](IntervalSums/CutOrdinal.lean) splits the reading into the true capped count and a set of older events. [CutExtra](IntervalSums/CutExtra.lean) charges at most two failures per such event in a row, even when its ordinal changes.
3. [CutIncidence](IntervalSums/CutIncidence.lean) groups these charges by event. [CutCharge](IntervalSums/CutCharge.lean) sums the decaying masses over all levels, accounts for both directions and transfers the bound to the original prices, including zero total price.
4. [CutReflect](IntervalSums/CutReflect.lean) reflects the events already selected in the forward pass. Starting the stride again at the opposite end could select different events. [CutGroups](IntervalSums/CutGroups.lean) proves that keeping only cuts between groups cannot increase the failure count.

## Corollary 8. Simultaneous counters and changes of decision

[CutStreams.simultaneous](IntervalSums/CutStreams.lean) sets the price of query $i$ to zero outside its set $S_i$ of streams. The product list uses $dB$ bits for $d$ streams. For every choice of event sets we can choose entries with

$$
\sum_i \omega_i E_i \le \rho\sum_i \lvert S_i\rvert\omega_i .
$$

The streams may depend on the same choices. If every query uses at most two streams, the right side is at most $2\rho\sum_i\omega_i$.

The decision bound holds for **every** history of proposals. For exact prefix $P$, proposals $A,B$ and cap $C$, report $\min(C,A+B)$. Below the cap also report the signed endpoints $P-A,P+B$ and the symbols in $(P-A,P+B]$. Adjacent cuts must agree on symbols they both report. [CutStable.passing](IntervalSums/CutStable.lean) proves that a passing pair of updates preserves the entire report, even after earlier errors. Thus each change of a fixed decision requires a failed update in a stream used by the query. The theorem `priced_decisions` combines the two bounds for fixed symbol assignments. The list length counts the counters alone.

## Theorem 9 and Corollary 10. Reading counts at one cut

Write $\ell=\lfloor\log_2(1+\text{positions}+\text{queries})\rfloor$. For $k$ blocks and $s=\min(k,\lfloor p\rfloor)$, the hard family in [CutCounterLower](IntervalSums/CutCounterLower.lean) has $2^s(2^k-1)$ positions and $k2^s$ queries. Each counter at the common cut answers a threshold question about a chosen slot. If the unweighted $L_p$ mean of the failure probabilities is at most $1/8$, the state set $S$ satisfies $2^{\min(p,\ell)\ell}\le \lvert S\rvert^{32}$. At $p=\infty$ use $s=k$ and exponent $\ell^2$.

[CutRelative](IntervalSums/CutRelative.lean) chooses an integer $b>c^2$ for a fixed approximation factor $c\ge1$. With slots of length $b^t$ the two possible uncapped counts are $m$ and $bm+1$. Since $cm<(bm+1)/c$, a relative estimate recovers the same comparison, including when $m=0$. Simultaneous success with $s=k$ requires at least $2^{k^2}$ states. For distributions the two logarithmic bounds above hold with $8(b+1)^2$ in place of $32$. Both results concern states that determine individual answers. For arbitrary LP lifts use Theorem 3.

## Theorem 11. From lists to an arc LP

[CutParameters.Data.build](IntervalSums/CutParameters.lean) starts with prefix sums $R$ and a common slot bound $g$. At step $j$ every coordinate increases by at most $g(j)-g(j-1)$. The level for scale $s$ is the least $t\ge0$ with $2^t\ge\min(s,g(n))$. For $0<\varepsilon\le1$ it chooses $l$ with $8/\varepsilon\le 2^l<16/\varepsilon$. The cap and stride at level $t$ are $2^{\min(t,l)}$ and $2^{\max(t-l,0)}$.

**Finite exponent.** For integer $P\ge p$ use $\delta=(\varepsilon/4)^P$. [CutPaths.witnesses](IntervalSums/CutPaths.lean) spends $\delta/d$ per coordinate. It constructs the tables before the paths and supplies a simultaneous extension of each path. One index addresses both directions of a coordinate. [CutRead.read](IntervalSums/CutRead.lean) bounds every score error in a query with zero failures by $2/2^l$. On any path, a failed query still has error at most one, since both scores use the same arc. [CutFormulation.Instance.finite](IntervalSums/CutFormulation.lean) imposes one constraint on the mean price of failed tests. For a signed objective the price of a query is the sum of its absolute coefficients and $P=1$ suffices.

**Uniform error.** [CutUniform](IntervalSums/CutUniform.lean) stores up to $2^l$ event positions per direction and level. [CutFormulation.Instance.uniform_tables](IntervalSums/CutUniformPaths.lean) proves that every original path has an extension passing every test. Retaining only passing paths gives one table family for all positive normalized weights and all exponents. [CutParameters.finite_bits and uniform_bits](IntervalSums/CutParameters.lean) bound the per-coordinate index lengths in both constructions.

**Transition coefficients.** With $B$ bits per index there are $((g(n)+1)2^B)^d$ choices of prefixes and indices at a cut. [CutLocal.row_split](IntervalSums/CutLocal.lean) assigns each endpoint test and each update to the transition entering its cut. A dummy transition handles cut zero. An empty interval has both endpoint tests and no updates. Given the arc labels at the addresses and additive original marginals, `readout_eq` recovers the original marginals, the score vector and the exact charge by a single linear map. It applies to all choices of entries.

**The graph.** In [CutGraph.Base](IntervalSums/CutGraph.lean) the original paths cover exactly the legal arc sequences. Each increment depends on the step and the arc taken. The graph adds an exact prefix and one list index per coordinate. The start test sets the prefixes to zero and the intervening edges enforce each increment. Theorems legal_iff and passing_iff characterize the accepted sequences for the averaged and uniform constructions.

**The LP.** [Layered.unitFlow_eq](IntervalSums/CutLayerFlow.lean) identifies the unit flows with the convex hull of path incidences. To decompose a flow we subtract a positive path at its minimum mass and normalize the remainder. The support strictly decreases. [CutArcLP](IntervalSums/CutArcLP.lean) proves that the projection preserves the original coordinates and both directions of the approximation. With $G$ original edge labels, $d$ coordinates, $n$ physical steps and $B$ bits per index, the LP uses exactly

$$
(n+1)G\left((g(n)+1)2^B\right)^{2d}
$$

nonnegativity inequalities before dropping unused variables. Forbidden edges have mass zero by equations. The averaged branch adds one mean-price bound. The uniform branch removes all transitions failing any test. The finite-exponent theorem uses the smaller index bound. The uniform theorem uses the same graph for all norms, including the maximum norm.

**Generating the lists.** [CutDyadic](IntervalSums/CutDyadic.lean) computes levels, precision and integer multiplicities with rational arithmetic. [CutTables.tables_spec](IntervalSums/CutTables.lean) proves the list guarantee for the actual enumeration. [CutConstruct.generate](IntervalSums/CutConstruct.lean) applies it at the grouped cuts of each coordinate. Its witness theorem also covers zero total price. For the averaged LP with rational masses and accuracy, `CutConstruct.finite` proves both inclusions for these particular lists.

**A signed objective.** [CutLongest](IntervalSums/CutLongest.lean) enumerates expanded edges, checks their endpoints and increments, and keeps one best continuation for each possible first edge. The recurrence distinguishes an unreachable suffix from a negative optimum. [CutRational](IntervalSums/CutRational.lean) computes the clipped arguments, rational rewards and failure penalties and proves the additive guarantee for the returned path. The solver handles rational weights directly.

**Executable entry point.** [CutConstruct.Problem.run](IntervalSums/CutConstruct.lean) takes rational data, a slot bound, the graph endpoints and increments, lists of coordinates and original arcs, and a Boolean test for the original graph. It chooses the levels and generates the counter tables before calling the rational recurrence. The input score evaluator must agree with the specified scores on rational vectors in the unit cube. The coordinate and arc lists must be complete. Under the input hypotheses, `Problem.correct` gives the additive guarantee for a nonempty language and `Problem.none_iff` characterizes failure. The returned sequence includes the initial dummy arc.

The literal enumeration can be extremely large. [Checks.lean](Checks.lean) exercises the decoder on lists of 1,024 entries and the rational solver on a two-step example with one dummy step. These tests complement the general proofs. They do not measure performance on large instances.

## Theorem 15. A common word

[CutCommonWord](IntervalSums/CutCommonWord.lean) adds the two endpoint vertices of a walk to each state of an ordered recursion. A derivation and a walk with fixed endpoints spelling its word determine a unique product derivation. With $s$ states, $t$ rules, at most $r$ parts per rule, $V$ vertices and maximum outdegree $\Delta$, the product has $sV^2$ states and at most $tV\max(V,\Delta)^r$ rules. When positions are prescribed, `common_word_layers` and `rule_card_layers` allow the maximum layer width in place of $V$.

[CutCommonWord.common_formulation](IntervalSums/CutWordFlow.lean) proves both directions of the flow description. The nonnegative variables are root masses and rule masses. Balance counts repeated child occurrences with their multiplicities. One law on compatible pairs realizes all additive rule and arc outputs at once. Empty rules and states of zero mass are allowed.

## Corollary 16. Scalar and vector scores

[CutJoint](IntervalSums/CutJoint.lean) uses each expanded edge as one letter. The letter marginals in Theorem 1 then determine all estimated vector scores and the mean failure price. For $n\ge1$ physical steps, the scalar word has $n+1$ letters, including the dummy transition. Assign that transition scalar contribution zero and shift interval endpoints by one to retain the original scalar scores. The graph specifies legality. The scalar data specify the contributions, queries and addresses. The result includes a matrix certificate with the bound of Theorem 1 evaluated at the expanded sizes. The vector projection uses a linear map and at most one more inequality.

[CutJoint.signed](IntervalSums/CutJointSolve.lean) calls the scalar dynamic program on the expanded graph, adding the estimated vector reward and subtracting the failure price on each transition. It proves the bound on visits, identifies infeasibility and recovers a path with loss at most $\eta\sum_z |v_z|+\varepsilon\sum_d |w_d|$.

## Size and tape bounds

[CutSize.counts](IntervalSums/CutSizeSlots.lean) derives the row bound of Theorem 11 using the increments of the allowed arcs to choose the slots. [CutSize.joint](IntervalSums/CutSizeJoint.lean) bounds the matrix for the common word in Corollary 16. [CutSize.signed_edges](IntervalSums/CutSizeSigned.lean) bounds the length of the actual edge enumeration for duplicate-free input lists. These are size estimates. [Words.Lists.Input.tapes_width](IntervalSums/MachineWordsWidth.lean) proves the tape bound for Theorem 7 and bounds the bits in an index of the printed list. [Words.Signed.rawTapes](IntervalSums/MachineDyadicSolve.lean) combines the construction of the slot map from the allowed arcs, table generation, graph expansion, score and price computation, path optimization and witness recovery with a polynomial-time score evaluator. See the [machine guide](Machine.md) for the separate tape results.
[VectorLP.tapes](IntervalSums/MachineVectorTapes.lean) prints the sparse LP
of Theorem 11 for all exponents, with bounds on the number of rows and
the running time from the original graph and query data.
[Joint.tapes](IntervalSums/MachineJointSolve.lean) proves the signed
optimization part of Corollary 16 from the original inputs, including
the projection to original arc names.

Run the project checks from the repository root with `lake build` and `lake env lean Checks.lean`.

[VectorLP.namedTapes](IntervalSums/MachineVectorNamedTapes.lean) reads the rational exponent and identifies the original arc names and address order in the output. [JointLP.rationalTapes](IntervalSums/MachineJointLPRationalFull.lean) prints the common formulation of Corollary 16 and verifies both score guarantees simultaneously.
