# Guide to the Lean proofs

[IntervalSums.lean](IntervalSums.lean) imports the complete development. The [README](README.md) lists the main results and their Lean entry points. Names below are relative to `IntervalSums`. Theorem and section numbers follow the separate companion manuscript *A Framework for Interval Sums: Dynamic Programming, Linear Formulations, and Tight Bounds*.

To inspect a statement, import `IntervalSums` and ask Lean for its type. For example, these commands display the upper and lower bounds on the number of inequalities.

```lean
import IntervalSums

#check IntervalSums.TheoremOne.capped_formulation
#check IntervalSums.Lower.theorem_three
```

The [counter proof guide](Counters.md) covers Sections 2.2, 2.4.1–2.4.2, 9 and 11.1–11.2. Lean proves the list and price bounds of Theorem 7, the decision bound of Corollary 8 and both width lower bounds in Theorem 9 and Corollary 10. [CutParameters](IntervalSums/CutParameters.lean) gives the finite and uniform path formulations of Theorem 11 and bounds the bits per coordinate. [CutLocal](IntervalSums/CutLocal.lean) expresses all scores and charges as sums over transitions. [CutArcLP](IntervalSums/CutArcLP.lean) proves equality of the path and arc projections. [CutRational](IntervalSums/CutRational.lean) computes the local rewards and runs the longest path recurrence with exact rational data. [CutConstruct](IntervalSums/CutConstruct.lean) derives the parameters and generates the required tables directly from rational inputs.

The [guide to adaptive cuts and capacities](Adaptive.md) covers Sections 2.3, 2.4.3–2.4.4, 10 and 11.3. For an existing recursion, start with [Layout.capacity_lift](IntervalSums/AdaptiveCapLP.lean). For the joint selection and admission problem, [Input.real_formulation](IntervalSums/MixedReal.lean) gives the size and both inclusions. The [four-tape statements](IntervalSums/ReportTapes.lean) also verify the output of the solver at the original capacities.

For Theorem 15, [CutCommonWord](IntervalSums/CutCommonWord.lean) constructs the product recursion and [CutWordFlow](IntervalSums/CutWordFlow.lean) proves the flow formulation for one distribution on compatible derivations and paths. For Corollary 16, [CutJoint](IntervalSums/CutJoint.lean) uses expanded transitions as letters in Theorem 1. [CutJointSolve](IntervalSums/CutJointSolve.lean) verifies the signed objective with the scalar dynamic program. The [machine guide](Machine.md) gives the tape bounds for these constructions.

[TheoremOne.formulation](IntervalSums/TheoremOneFormulation.lean) gives the full inequality bound and both inclusions. The [two branches of the proof](#theorem-1-for-long-words) meet at the common matrix model [JointLP](IntervalSums/JointLPDefinition.lean). For rational inputs, [Closed.printLP_formulation](IntervalSums/GramVerified.lean) gives these guarantees for the [printed matrix](#the-printed-rational-matrix) without any bit budget or oracle growth hypothesis. [Closed.printLP_construction](IntervalSums/GramConstruction.lean) includes the time bound under polynomial primitive and score costs.

[TheoremOne.capped_formulation](IntervalSums/TheoremOneFormulation.lean) and [Corollary.capped_endpoints_formulation](IntervalSums/CorollaryFormulation.lean) cap the parameter at $Q$. Both use the same combination of the small-parameter and uniform estimates. For the actual printer [Closed.printLP_capped](IntervalSums/MachinePrinted.lean) transfers both bounds on the same matrix, allowing a factor of five in the polynomial degree. Its reader is a four-tape machine starting with the dense matrix. See [the machine proofs](Machine.md) for what has been implemented at the level of individual bits.

## Theorem 3

[Lower.theorem_three](IntervalSums/Distinct.lean) proves the lower bound even for binary words with pairwise distinct left endpoints. The construction in Section 8 avoids using an index pair in two different parity equations. Lean instead samples independently and makes the left endpoints distinct in a separate step. Given $D$ queries on $l$ positions, insert $D$ positions, one just before the start of each query. Order insertions at the same cut by query index. Each new interval starts at its own insertion. Its intersection with the old positions is exactly the original interval. Restrict any approximating lift by fixing the inserted marginals to zero. Both inclusions survive because marginals agree exactly and all true realizations on this face have zeros at the inserted positions. The transfer preserves all weights and costs no inequalities.

Apply this to a hard instance of length $\lfloor n/2\rfloor$ with parameter $t/3$. It has at most $\lfloor n/2\rfloor$ queries, so the insertions fit. Since $3\lfloor n/2\rfloor\ge n$ for $n\ge2$, the inner logarithm cannot decrease. This proves the claimed exponent even for pairwise distinct left endpoints. [EndpointLower](IntervalSums/EndpointLower.lean) transfers the result to any prescribed set of cuts in Corollary 6. The earlier theorem name below is retained for compatibility.

The statement [Lower.theorem_two](IntervalSums/TheoremTwo.lean) uses binary logarithms. Its conclusion [HardInstance](IntervalSums/LowerAsymptotic.lean) specifies a concrete family of unrestricted binary instances with at most $n$ counts, positive integer scales and the uniform probability measure. The affine lift and its inequality index type are quantified universally. The size is the number of slack functions. The equation domain is arbitrary and closed under affine combinations.

| Part of the proof | Lean entry point |
| --- | --- |
| Existence of an expanding triple system and right sides violated by every assignment | [Expansion](IntervalSums/Expansion.lean) |
| Consistent parity laws and a signed measure negative on the quadratic | [Parity](IntervalSums/Parity.lean), especially `exists_parity_system` |
| Variance identity for shared prefixes | [Threshold](IntervalSums/Threshold.lean), `Prefix.telescope` |
| Products of the experiments and the contribution of one rectangle | [ThresholdProduct](IntervalSums/ThresholdProduct.lean) and [ThresholdAverage](IntervalSums/ThresholdAverage.lean) |
| Lifting the signed average to a nonnegative rank bound | [ThresholdRank](IntervalSums/ThresholdRank.lean), `threshold_lift` and `matrix_lower` |
| Reading products from counts and repairing noncanonical words | [LowerCounts](IntervalSums/LowerCounts.lean) and [LowerRows](IntervalSums/LowerRows.lean) |
| Extending the error budget and factoring the slack matrix | [LowerBudget](IntervalSums/LowerBudget.lean), [LowerFarkas](IntervalSums/LowerFarkas.lean) and [LowerFactor](IntervalSums/LowerFactor.lean) |
| Padding words, counting the inequalities and choosing the parameters | [LowerInstance](IntervalSums/LowerInstance.lean), [Lower](IntervalSums/Lower.lean), [LowerParameters](IntervalSums/LowerParameters.lean) and [LowerMain](IntervalSums/LowerMain.lean) |

Two details of the formal proof differ from the presentation. The auxiliary bits are deterministic functions of the original bits, so the signed measure can be extended by an injective map. Its point masses still have magnitude at most one. For the threshold lifting, the induction splits the signed measure into the projection forgetting one bit and the two restrictions fixing it. This sums the ternary expansion without constructing a separate list of all its terms.

## Lower bounds for varying lengths and prescribed endpoints

[Length](IntervalSums/Length.lean) gives `Lower.arbitrary_length`. For $s=\min\{p,Q\}$ take $n=\lceil Q 2^s\rceil$. For every fixed degree $d$ the lower bound is at least $n^d 2^{c Q\log_2(2+s)}$ for sufficiently large $Q$. The constant $c$ is independent of $d$ and $p$.

[Endpoints](IntervalSums/Endpoints.lean) restricts an arbitrary lift to the face where all unused bit marginals vanish, without adding inequalities. The proof uses the exact letter coordinates in both inclusions. [EndpointLower](IntervalSums/EndpointLower.lean) proves `Lower.Endpoints.prescribed` for every increasing embedding of the ordered set of prescribed cuts. The construction puts a bit immediately after each prescribed cut except the last. The number of selected positions in each transplanted interval is unchanged.

## The joint hull and the error norm

[MixedNorm](IntervalSums/MixedNorm.lean) defines the weighted norm, its dual and the two inclusions in (1). Empty sets of addresses have maximum error zero. [Duality](IntervalSums/Duality.lean) proves the upper inequality and exhibits a maximizing error vector at every radius in `Mixed.dual_exact`. The finite exponent case uses an arbitrary real $p>1$. The endpoints are handled separately.

[Reuse](IntervalSums/Reuse.lean) proves Theorem 2 in `Mixed.Approx.reuse`. It transfers feasible pairs, nonemptiness and boundedness, and bounds the difference of the two suprema. The side constraints may be arbitrary predicates on the letter and auxiliary variables. The objective error for a single linear functional is `Mixed.Approx.objective_error`.

[Lift](IntervalSums/Lift.lean) defines the joint hull, a finite probability LP and its projections. Theorem `binary_exact` gives the exact formulation with at most $2^n$ inequalities used after Theorem 3.

[Common](IntervalSums/Common.lean) proves `Columns.simultaneous`. Index the columns by every accepted word and every permitted rank vector for it. Add the inequality that the mean penalty at each address is at most $324/q_0$. An accepted word admits a distribution satisfying all the inequalities at once, by using all shifts uniformly. Conversely every feasible distribution induces a distribution on accepted words. Replacing the exact scores by the unrounded evaluation changes every coordinate of the mean by at most $3\varepsilon/16+324/q_0$. Both projections use the same letter marginals. The proof gives the inclusions in (1) simultaneously for all weights and exponents. The number of columns is still uncontrolled for long words.

[Separation](IntervalSums/Separation.lean) and [WordObjectives](IntervalSums/WordObjectives.lean) prove the converse using finite-dimensional separation. The statement `Mixed.approx_iff_word_error` relates the inclusions directly to the maximum over accepted words. [Weights](IntervalSums/Weights.lean) analyzes the choice of query weights.

## Local masses and projections

[Flow](IntervalSums/Flow.lean) and [FlowGlue](IntervalSums/FlowGlue.lean) prove `Flow.System.feasible_iff_realizes`. The flow equations characterize the distributions on accepted expansions through their expected tuple counts. All additive outputs use the same distribution. Two children in the same state contribute twice.

[Weighted](IntervalSums/Weighted.lean) proves both inclusions for the fixed address weights in Section 5.1. A single inequality bounds the mean penalty. The weighted sum of absolute errors is bounded even when some weights vanish. [FlowLift](IntervalSums/FlowLift.lean) proves that a transition system implementing the individual coordinates and rows has exactly the column LP's projection. The theorem `Flow.weighted_flow` applies this result to the rounded scores.

[Coordinates](IntervalSums/Coordinates.lean) expresses each individual score as a sum over the actual tree, with the base value paid exactly once at the root. [CompactLP](IntervalSums/CompactLP.lean) applies the projection theorem to the concrete grammar. One expansion simultaneously emits all letter indicators, the rounded scores and the penalty. The result is the one-row formulation of Section 5.1.

For the physical coordinate, take all grid weights equal to zero. [ExactGrid](IntervalSums/ExactGrid.lean) proves that the comparisons at every integer cut are exact once $n+1\le 2^m$. In [ExactFlow](IntervalSums/ExactFlow.lean), each address gets a separate penalty row by reading the same tree with a unit vector of weights. The transition LP then has exactly the projection of the common formulation on columns. [ShortBound](IntervalSums/ShortBound.lean) gives the size and both inclusions together when $n\le 1/\varepsilon$.

### A bound for all lengths

[AddressBound.formulation](IntervalSums/AddressBound.lean) assigns each address $d$ the weight $w_d$ equal to the norm of its unit vector. For an address of query $i$ this is $\mu_i^{1/p}$, with the value one at infinity. The triangle inequality gives

$$
\lVert v-u\rVert \le \sum_d w_d |v_d-u_d|.
$$

Apply the fixed-weight LP with accuracy $\varepsilon/B$ for $B=\max\{1,\sum_d w_d\}$. This proves both inclusions for one polytope chosen before the objective, with size at most $2^{CB/\varepsilon}N^{O(1)}$. This alternative proof is useful, for example, when $p=1$ and the weighted mean number of addresses is bounded. Without such a restriction $B$ can be much larger than $\log_2(2+\beta)$.

## Local tables for long words

Sections 4–7 use local consistency on a tree. The following lemmas explain these local constraints. The [signed formulation](#a-signed-formulation-for-the-record-catalogue) supplies the LP used in the proof of Theorem 1.

| Ingredient | Checked statement |
| --- | --- |
| Prefix tests | [Comparison](IntervalSums/Comparison.lean) gives a finite family of seeds, the comparison error for each fixed input pair and the number of possible requests. [ComparisonQuantile](IntervalSums/ComparisonQuantile.lean) bounds the weighted loss of proxy comparisons. |
| Adaptive requests | [Dependency](IntervalSums/Dependency.lean) permits a set closed under dependencies to be read first. [DependencyWalk](IntervalSums/DependencyWalk.lean) applies this to batches of comparisons, including a different prefix of each walk. |
| Gluing | [EdgeTables](IntervalSums/EdgeTables.lean) defines the balance equations before the script is chosen. The theorem `Flow.Transcript.Choice.realize` obtains a distribution on expanded trees with the original root and tuple masses. [BatchFlow](IntervalSums/BatchFlow.lean) specializes it to schedules of walks with the same tapes and thresholds on shared edges. In [AdaptiveBatch](IntervalSums/AdaptiveBatch.lean), `Comparison.Batch.lift_forest` allows each walk to choose its threshold from earlier transcripts. Each edge must retain all predecessors of every walk that it carries. |
| Projection | [SixMarks](IntervalSums/SixMarks.lean) recovers the joint law of three labels from six neighboring tests. [LabelTransport](IntervalSums/LabelTransport.lean) proves deletion, coarsening and the expected mismatch identity. |
| Replacement | [FlowRenewal](IntervalSums/FlowRenewal.lean) proves the cancellation of the local discrepancies. [Sampling](IntervalSums/Sampling.lean) derives the bound for a computation with the specified conditional laws at starts and discarded slots. |
| Anchors | [Anchor](IntervalSums/Anchor.lean) constructs the adaptive subdivision and proves the weighted local bound. [AnchorEnergy](IntervalSums/AnchorEnergy.lean) gives the mean bound under the coverage and shift hypotheses. [AnchorCode](IntervalSums/AnchorCode.lean) and [AnchorPivots](IntervalSums/AnchorPivots.lean) bound the description and probe budgets. |
| Size | [UpperCapacity](IntervalSums/UpperCapacity.lean) sums the list capacities. [Upper](IntervalSums/Upper.lean) gives the size conversion for both parameter regimes, conditional on the allocation and indexing bounds. [UpperParameters](IntervalSums/UpperParameters.lean) checks the final numerical error budget. |

### How many comparisons does a pivot need?

A fixed allocation of the worst possible number of comparisons to each pivot would be too expensive. In [PivotSchedule](IntervalSums/PivotSchedule.lean) each pivot inherits an interval of bins from earlier answers. Its length determines how many comparisons the pivot uses. The sum of the lengths of the comparison lists equals the walk count of the realized search tree for every transcript.

[SharedBudget](IntervalSums/SharedBudget.lean) gives each comparison a stable name consisting of its pivot and its index at that pivot. Suppose that $P$ pivots use at most $R$ comparison walks in total, each with $T$ steps. Unused names have a forced reply. [Padding](IntervalSums/Padding.lean) removes them before looking up a mass and proves the padded equations from the original equations. [Unary](IntervalSums/Unary.lean) and [WalkAllocation](IntervalSums/WalkAllocation.lean) bound the number of records by

$$
2^{P+R+(36T+11)R}.
$$

Thus `Comparison.Batch.Budget.lift` requires no separate worst-case allocation for each pivot. [SparseAllocation](IntervalSums/SparseAllocation.lean) also bounds the number when at most $v$ pivot names are active. For $P\le v2^b$ replace $P$ in the exponent by $v(b+3)$.

[PivotWalk](IntervalSums/PivotWalk.lean) uses one seed to execute the searches. [PivotBounds](IntervalSums/PivotBounds.lean) identifies the ancestor supplying each nontrivial range boundary. In [RawMarginal](IntervalSums/RawMarginal.lean) the ordered pair laws survive conditioning, and summing over the transcripts recovers the original mass of each raw position. [PivotLaw](IntervalSums/PivotLaw.lean) derives `Comparison.Pivot.mean_charge` for one group from these local table constraints. Its hypotheses on the entries are independent of the quantile thresholds. Only individual raw marginals must agree across seeds.

### What happens when different edges use different lists?

[PivotPrune](IntervalSums/PivotPrune.lean) keeps the original names after pruning. For a pivot tree of height at most $a$, choose at most $s$ marks and let $2^a\le s2^b$. There are at most $s(b+2)$ pivots after adding their ancestors and at most $s(b+2)^2$ walks if the maximum bin index is at most $2^a$. [SparseFlow](IntervalSums/SparseFlow.lean) and [PivotFlow](IntervalSums/PivotFlow.lean) glue these searches for one pivot tree on an arbitrary acyclic system. In `Comparison.Pivot.lift_selected` the choices may be made after the masses are fixed. Every incident tuple must include the shared pivots of the edge.

[PivotDeletion](IntervalSums/PivotDeletion.lean) proves that a function of the selected guesses has the same expectation when extra marks are read. [PivotOrder](IntervalSums/PivotOrder.lean) proves ordering even for incorrect comparisons. [TestLaw](IntervalSums/TestLaw.lean) and [PivotLabels](IntervalSums/PivotLabels.lean) recover the joint label law if the number of slots is at most $s/2$. Only the two neighbors per proposed label are needed. [PivotBalance](IntervalSums/PivotBalance.lean) proves the state equation for every atom of this law by linearity in the masses for individual cuts.

Different lists can request the same pivot. [WideAllocation](IntervalSums/WideAllocation.lean) embeds their records in a common space of names without increasing the count. [Overlay](IntervalSums/Overlay.lean) admits only records agreeing on the overlap. In [Overlapping](IntervalSums/Overlapping.lean), `Comparison.Pivot.covered` fits every partial execution on the union of the lists into this family. The cardinality is at most the product of the individual counts. The theorem `Comparison.Pivot.marginal` recovers the mass for any retained subset, including when a single raw observation is held fixed throughout the read.

[SparseSize](IntervalSums/SparseSize.lean) counts records with all allowed numbers of descriptors and with the worst-case walk budgets. The theorem `Upper.sparse_size` converts this count to the manuscript bound for $\beta\le\sqrt{Q}$ under the allocation and indexing hypotheses.

### Partial descriptors in Section 7.3

At a target, the table gives a distribution only on the requested descriptors. Sampling the entire subdivision would require a stronger LP. Sampling the cells independently could lose a correlation that the edge equations preserve.

The Lean proof uses a variant of the search in the manuscript. It retains the original pivot tree, numbers bins across the description, and lets each pivot use its own cell's thresholds. The main entry points are [Cells.descriptor_transcript](IntervalSums/BandDescriptors.lean) for the conditional label laws and [Cells.source_charge](IntervalSums/SourceRisk.lean) for the error at one source. Both are in the namespace `Comparison.Pivot.Band`.

**Numbering the bins.** Index marks from zero in their original order. A refined cell with first index $o$ and $n$ marks reserves the $n$ indices starting at $o$. Let its nonempty quantile bins be numbered from $0$ to $k$, where $k<n$. The cell uses the interval $[o,o+k]$. Give each unrefined mark a singleton interval with constant readout. Two marks in the same unrefined leaf may thus have the same physical position. The offsets already in the refined descriptor suffice to reconstruct the reserved interval.

Start the first search on the whole range. A pivot with inherited interval $[l,r]$ returns a bin $g$ and gives $[l,g]$ and $[g,r]$ to its children. At a midpoint $j$ the pivot asks whether the answer is at most $j$.

* For $j<o$ the answer is false.
* For $j\ge o+k$ the answer is true.
* Otherwise use the local comparison against the boundary of bin $j+1-o$.

[BandSearch](IntervalSums/BandSearch.lean) budgets a walk even at a forced branch, where its reply has no influence. [BandOrder](IntervalSums/BandOrder.lean) proves that each pivot returns a bin in its own interval for **every** transcript. A pivot in an earlier cell cannot exclude any bin in the current cell by imposing a lower bound. The symmetric statement holds for upper bounds. Thus any bound excluding a correct bin comes from a pivot in that same cell. The two child intervals have combined excess size $(g-l)+(r-g)=r-l$. The previous bound of $s(b+2)^2$ walks applies once to the whole tree under the hypotheses of [Scale](IntervalSums/PivotFlow.lean).

**Deleting descriptors and replies.** Let $V(K)$ be the marks requested by $K$ together with their pivot ancestors. Write $D(K)$ for the partial descriptors on $V(K)$. For $K\subseteq J$, let $\pi$ restrict a descriptor to $V(K)$. Once the smaller descriptor and its visible replies are fixed, every extension asks the same probes there. [BandRestriction](IntervalSums/BandRestriction.lean) proves this by following the dependencies of each midpoint.

Write $w_J(v,y)$ for the unnormalized mass of a descriptor and transcript. For any descriptor $u$ on $V(K)$ and replies $z$ on its slots, [Band.mass_restrict](IntervalSums/BandTable.lean) proves

$$
\sum_{v:\,\pi(v)=u}
\sum_{y:\,y|_{V(K)}=z} w_J(v,y)
=
\sum_{y:\,y|_{V(K)}=z} w_K(u,y).
$$

First sum out the probes outside $V(K)$ separately for each $v$. The remaining probe record is common to all extensions. The original descriptor marginalization equation now applies. This argument also covers an empty fiber and an observation of mass zero. [BandCondition](IntervalSums/BandCondition.lean) permits a further request after fixing any observation on the descriptor and replies of an earlier request $H$. [BandTranscript](IntervalSums/BandTranscript.lean) identifies the resulting total mass for a specified transcript with its original table entry.

**From tests to labels.** A tail probability uses one mark per slot. Positivity of an atom uses at most two neighboring marks per slot. If $|H|+2|I|\le s$, these requests fit the common budget. [BandEdge](IntervalSums/BandEdge.lean) also permits separate overlapping lists on an edge. For each tail, only that tail's keys and $H$ have to fit. Its equation uses the edge packets even if the tuple permits larger requests. [BandFlow](IntervalSums/BandFlow.lean) attaches the verification transcripts to the ordinary flow when each incident tuple agrees with the edge on the retained pivot rules.

[Combine](IntervalSums/Combine.lean) treats several sources using a joint table. Hold the right record fixed while summing out the left record, then exchange their roles. The result applies recursively whenever each relevant section satisfies its own equations. [TerminalLabels](IntervalSums/TerminalLabels.lean) combines the raw and proxy records. For slots of equal resolution the unnormalized mean absolute difference of the counts equals the sum of the two-key disagreement masses. [MultiSublist](IntervalSums/MultiSublist.lean) proves deletion and permutation of slots, and [MultiGrid](IntervalSums/MultiGrid.lean) proves coarsening by a separate factor in each slot. [MultiStart](IntervalSums/MultiStart.lean) shows that the entire starting vector is fixed if each individual test has zero disagreement mass.

**Error at one source.** [BandRisk](IntervalSums/BandRisk.lean) uses ordered pair marginals within each cell. The local integers may restart at zero in the next cell. The argument conditions on the full search transcript and removes the conditioning before using the single-mark equations across seeds. In the formal variant a cut $v$ is charged to a cell only if two possible readouts $y,z$ satisfy $y\le v<z$. [MovingCuts](IntervalSums/MovingCuts.lean) proves that such a cell is unique when it exists and that discarding the other weights preserves the mismatch. For a full source descriptor of common mass $M$, [SourceRisk](IntervalSums/SourceRisk.lean) therefore bounds the seed average of the weighted number of disagreeing tests by

$$
2M\sum_a |\alpha_a|.
$$

Here $a$ indexes incidences, so ties and the two roles of a singleton are allowed. The Lean statement multiplies both sides by the number of seeds. It assumes the single-mark marginals agree across seeds, each visible cell lies in the source index range, and the walk parameter is at least the largest cell multiplicity and the local bit depth plus ten.

[BandHonest](IntervalSums/BandHonest.lean) and [SourceRaw](IntervalSums/SourceRaw.lean) construct the local tables for truthful assignments and their finite mixtures. [TestTransport](IntervalSums/TestTransport.lean) cancels the intermediate masses of a fixed test along a specified route, provided at most one child continues that route on a tuple of nonzero test mass. Only the original route of a mark enters this identity. The added copies of an ancestor may branch.

### Physical marks and sampled sources

**Which number does a mark represent?** [Subdivision.actual](IntervalSums/AnchorWitness.lean) retains the two recursive subdivision proofs for the sorted coordinates of the $q-1$ interior marks, where $q=2^a$. [PhysicalDescriptor](IntervalSums/PhysicalDescriptor.lean) constructs the admissible full descriptor from those proofs. Its local integer at each pivot decodes to the left endpoint of the same final cell used by the rank estimate. This covers tied coordinates, empty roots and $q=1$. [PhysicalVerifier](IntervalSums/PhysicalVerifier.lean) proves that a retained name, its header and the physical coordinate determine that integer, the decoded position and all truthful replies. The other names can be forgotten.

**One physical block.** [PhysicalRows](IntervalSums/PhysicalRows.lean) constructs the table entries for the block. [PhysicalAnswer](IntervalSums/PhysicalAnswer.lean) proves that for each seed precisely one complete answer has mass one. It is characterized by truthful answers to the probes selected by that transcript and zero at unused slots. [PhysicalRisk](IntervalSums/PhysicalRisk.lean) identifies the conditional single-mark masses on this transcript. Write $w$ for the width of the rank block. The mean weighted absolute difference between the decoded rank estimate and the complete subdivision estimate is at most

$$
2\frac{w}{q}\sum_i|\alpha_i|.
$$

For cuts of nonzero weight inside the block, [PhysicalEstimate](IntervalSums/PhysicalEstimate.lean) bounds the error relative to the actual rank by $(w/q)\sum_i|\alpha_i|(3+A_i)$, where $A_i$ is the ambiguity of cut $i$. It proves the bound with $A_i=0$ under $D\ge 2$ and $2^f/q\le 2^{D-2}$. Here the block is fixed before the seed is drawn.

**What survives sampling?** A sampled tree may depend on the seed. Even its full descriptor can change. Fix a header, an incidence list and its thresholds. For a retained name $c$ and local offset $i$, [PooledCell](IntervalSums/PooledCell.lean) proves that the original pivot number is the same in every descriptor containing $c$. Pool the occurrences of $c$ before applying the comparison estimate. The sample space in this estimate includes the occurrence and the full transcript. It suffices that, for each original pivot, name and raw number, the **sum** of masses over matching occurrences is independent of the seed. [RetainedMass](IntervalSums/RetainedMass.lean) proves the bound under exactly these single-mark equations and the per-occurrence normalization hypotheses. In particular there is no conditional independence assumption on the omitted cells.

[Witness.sampled_charge](IntervalSums/SampledSource.lean) specializes this argument to actual subdivisions with arbitrary seed-dependent nonnegative weights. It bounds the average weighted number of mismatches by twice the total incidence weight times the total source mass at a reference seed. The proof uses each occurrence's own truthful transcript.

**Routing.** [MarkRoute](IntervalSums/MarkRoute.lean) works on the decorated grammar. The recent turns determine the rank interval of a descendant. A threshold strictly between the endpoints travels down exactly one existing child or stops. A split threshold stops immediately. The theorem `verified_mark` identifies the verifier's cut with the source block's actual mark on a canonical derivation. The theorem `transport` equates the sum over sources and the sum over verifiers of a test conserved at the active states.

**Counting records.** [BandSize](IntervalSums/BandSize.lean) encodes the retained names by their pruned forest, the ordered original indices and the offsets. [PhysicalBudget](IntervalSums/PhysicalBudget.lean) instantiates the code on the perfect pivot tree, including zero selections. [PhysicalFamily](IntervalSums/PhysicalFamily.lean) counts products of physical rows for the verification, meeting and target allocations together, with one shared seed per distance. The theorem `Upper.physical_size` bounds every fixed polynomial in the resulting catalogue by $2^{O(Q\log_2(2+\beta))}N^{O(1)}$ for $\beta\le\sqrt{Q}$, provided the external index of header and allocation choices fits the stated allowance. For the signed formulation, [SourceSize](IntervalSums/SourceSize.lean) bounds the index for a fixed number of physical layers. [ExpandedSize](IntervalSums/ExpandedSize.lean) allows a different short header at each physical position.

### Transporting one comparison

The two estimates at a source have different inputs. In a sampled tree every mark has a definite raw position. A fractional table may specify only one- and two-mark marginals. The following proofs keep these cases separate.

**Different budgets on incident tuples.** The number of available walk slots at a pivot depends on the local request budget. [StableSlots](IntervalSums/StableSlots.lean) names a slot by its pivot, numerical walk index and slot within that walk. It extends an entry by empty slots without changing the cardinality of its record family. [CrossBudget](IntervalSums/CrossBudget.lean) proves that a pivot retained by two requests cannot need more walks than the smaller budget. Agreement of the rules and replies on its pivot path gives identical probes and proxy readouts.

[StableSearch](IntervalSums/StableSearch.lean) shows that the restriction of the larger request is a legal record at the smaller one. Neither walk budget has to dominate the other. [ResizeValid](IntervalSums/ResizeValid.lean) identifies the valid padded transcripts for the same retained set by a bijection. Thus [StableLaw](IntervalSums/StableLaw.lean) can index all incident sums by the transcripts of one reference allocation. Its balance theorem first deletes extra tuple descriptors and then uses the edge equations for the common records.

**Sampled trees.** [VerifierFibres](IntervalSums/VerifierFibres.lean) counts each occurrence of a tuple in a draw, including repeated occurrences. For any law realizing the flow, these counts recover the tuple mass. [CanonicalSite](IntervalSums/CanonicalSite.lean) uses the rank-tree identity at the verifier. [SampledVerifier](IntervalSums/SampledVerifier.lean) and [RoutedSource](IntervalSums/RoutedSource.lean) identify each pooled single-mark mass with the corresponding sum at the sources. The input consists of the verifier locations and counts, the retained names, conservation on the active edges, and the original source seed equations.

[SparseVerifier](IntervalSums/SparseVerifier.lean) proves that checking a source answer at separate verifiers with their own budgets determines its entire truthful transcript. Conversely, the truthful transcript admits checks selecting just one mark at each verifier. Its pivot ancestors suffice to reconstruct the probes. [VerifiedEstimate](IntervalSums/VerifiedEstimate.lean) bounds the error of the sampled ranks under these local checks. The version for $q=1$ uses the actual weights at each seed, since an empty list of marks cannot certify the total source mass.

**Fractional tables.** Fix one header and write $M$ for the sum of its source occurrence masses. [CountCost](IntervalSums/CountCost.lean), theorem `Full.terminal_charge`, proves that the weighted absolute differences of raw and proxy counts, summed over terminal tuples and averaged over seeds, are at most $2M\sum_i |\alpha_i|$. It assumes feasible flows, the local pair laws, the single-mark equations at the source, and the balance and support conditions for the two arms and the target. Here is how a test contributes.

1. [TargetRoute](IntervalSums/TargetRoute.lean) follows the unique child containing a physical cut. It transports the individual threshold disagreements to the target root. It includes a computation that terminates immediately.
2. [MeetingRoute](IntervalSums/MeetingRoute.lean) accounts for missing children on both arms of a meeting, including unary transitions in either direction. [Transfer](IntervalSums/Transfer.lean) combines the target path with these two arms or a local source. The masses on intermediate tuples can differ from the entries used to read the source at the end of the route.
3. [SourceTest](IntervalSums/SourceTest.lean) expresses the total loss as the sum of one-based threshold tests. [OneMarkTest](IntervalSums/OneMarkTest.lean) evaluates each such mass using just the raw number of the mark and the probe record of its pivot path. [PathCost](IntervalSums/PathCost.lean) gives its linear coefficients. [PathRows](IntervalSums/PathRows.lean) allows summing over all other names before evaluating this test. [PathLink](IntervalSums/PathLink.lean) derives the meeting inequality from balance, support and domination of those entries.

**Header size.** [ShortHeader](IntervalSums/ShortHeader.lean) recovers the root and both boundary cells relative to a reference in the source or a touching target. [ShortHeaderSize](IntervalSums/ShortHeaderSize.lean) counts a fixed number of families of such headers, the seeds and the physical rows together. For $r$ families and $K$ distances the headers use at most $r(16\,\mathrm{digits}(n)+24(P+K+10)(m+1)^2)$ bits, where $q_0=2^m$. The count below allows the number of families to grow with the resolution.

### A signed formulation for the record catalogue

There are two ways to obtain the edge equations. The preceding sections derive them by deleting local requests, as in the manuscript. The following variant keeps all linear identities of truthful records. This gives a shorter route to an existence theorem for a small LP. The [rational construction](#the-printed-rational-matrix) implements the corresponding linear identities using a Gram matrix.

**Which variables does the LP use?** For each accepted word $x$, let $M_x$ be its vector of local record masses, averaged over shifts. Write $Y_x$ for the proposed vector of reported scores and $e_x$ for its letter indicators. In the space of records and outputs intersect

$$
\mathrm{aff}\{(M_x,e_x,Y_x) \mid x\text{ accepted}\}
$$

with the inequalities $M\ge 0$. Project onto the last two components. [SignedRecords](IntervalSums/SignedRecords.lean) and [SignedApprox](IntervalSums/SignedApprox.lean) use an extra coordinate fixed to one to handle even the case of no accepted word. [LinearRows](IntervalSums/LinearRows.lean) gives at most one equality per coordinate, including that extra coordinate. This bound uses a linear projection and gives no algorithm for computing its coefficients efficiently.

In a proof about a feasible point one can now write

$$
(M,e,Y)=\sum_x s_x(M_x,e_x,Y_x),\qquad \sum_x s_x=1.
$$

The coefficients $s_x$ may be negative. They do not appear in the LP. Every linear identity of the truthful vectors survives. **An inequality valid on all truthful vectors need not survive.** For example, to retain bounds on the probabilities of the directional shift records, [SignedShifts](IntervalSums/SignedShifts.lean) adds their slacks as nonnegative coordinates. The proof distributes $s_x$ uniformly over all shifts of $x$ without indexing LP variables by shifts.

**Why are the sampled tuple masses nonnegative?** [IndexedRows](IntervalSums/IndexedRows.lean) writes the probe equations on the finite index used in the count. [JointRaw](IntervalSums/JointRaw.lean) derives all raw marginals from single-key deletions. [PanelSlots](IntervalSums/PanelSlots.lean) allows several slots to refer to the same key. [JointTable](IntervalSums/JointTable.lean) and [JointBundle](IntervalSums/JointBundle.lean) express the simultaneous equations as linear subspaces. They apply each source's equations with all other entries fixed.

For an allowed list, let $L_x$ be its truthful joint label law, with any earlier observation included in the mass. Its joint tails depend linearly on $M_x$. The signed combination of the records satisfies the same linear equations and is nonnegative. It therefore defines a genuine law on labels by the two neighboring tests per slot. By finite differences, that law integrates **every** function of the whole list exactly as $\sum_x s_x L_x$ does. This is [Signed.labels](IntervalSums/SignedLabels.lean). In particular all list events have nonnegative mass. The proof uses no independence between the sources after taking the signed combination.

[PhysicalJoint](IntervalSums/PhysicalJoint.lean) constructs the truthful joint entries, and [PhysicalRead](IntervalSums/PhysicalRead.lean) identifies their readouts with the positions and proxy values of the full search, including earlier observations. [PointLabels](IntervalSums/PointLabels.lean) identifies a deterministic label as the last successful threshold. [PointBundle](IntervalSums/PointBundle.lean) treats arbitrary finite families. [PhysicalSlot](IntervalSums/PhysicalSlot.lean) also supplies the empty record for an unused source.

**What is counted?** In [JointStorage](IntervalSums/JointStorage.lean) each catalogue has one panel of at most eight raw answers shared among all its sources. Each answer stores its address, leaf name and number. Thus it can be decoded even if the corresponding probe record is empty. The proof reconstructs the supported entries from the counted codes, interpreting all invalid entries as zero. [JointTests](IntervalSums/JointTests.lean) proves positivity for a nonnegative function of a fitting list using just those stored coordinates.

**What if two patterns use the same indices?** One catalogue has only one source at each fixed distance, depth and grid. A second pattern can need a different source there. Indexing the patterns separately and imposing positivity on each of them would leave the sign of a joint event undetermined.

The layout in [CatalogueSampling](IntervalSums/CatalogueSampling.lean) reserves a constant number $e$ of simultaneous catalogues for an ordinary tuple. At a fixed word and shift it stores the product of their entries. It averages this product over shifts. The LP requires the resulting joint coordinates to be nonnegative. It is enough to use the raw panel of just one factor if all raw tests together require at most eight answers.

For two factors suppose $f$ and $g$ are tests whose nonnegativity follows from the first and second table, respectively. If the signed coefficients are $s_\omega$, then for each column $d$ of the second table the weights $s_\omega M_2(\omega,d)$ have nonnegative first table. Hence $s_\omega f(\omega)$ has nonnegative second table and $\sum_\omega s_\omega f(\omega)g(\omega)\ge 0$. [SignedProduct](IntervalSums/SignedProduct.lean) proves this argument for any finite number of factors, and expands every nonnegative payoff of all the labels into joint point events. When two roles refer to one physical mark, they can read the same truthful position at the same seed. An inconsistent event that vanishes on each truthful word still has mass zero after signing.

For $J$ ordinary tuple indices and fixed numbers of simultaneous catalogues and header families, [CatalogueLP](IntervalSums/CatalogueLP.lean) gives one nonnegativity inequality per catalogue entry and $2|D|K$ additional inequalities for the shift slacks. Here $D$ indexes score addresses and $K$ is the number of distance levels. The catalogue has at most

$$
|J|\cdot 2^{C Q\log_2(2+\beta)} N^C
$$

entries in the regime $\beta\le\sqrt{Q}$ under the allocation bounds. The proof [JointCatalogue](IntervalSums/JointCatalogue.lean) includes the names, keys, seeds and all simultaneous physical rows. The product costs at most the $e$-th power of the largest catalogue for each ordinary tuple. Thus the bound counts $|J|$ just once. [SourceFrame](IntervalSums/SourceFrame.lean) takes $J$ to be the ordinary tuple with its remembered turns. The short header and seed already occur inside the catalogue. For $m=a+\lceil\log_2 Q\rceil$ the proof keeps $m+2(m+1)$ turns. [SourceSize](IntervalSums/SourceSize.lean) bounds the number of such tuples by $N^{74+3(3(a+2)+2)}$. This uses the scale reduction with precision parameter $\varepsilon$ and assumes that $N$ dominates $32,n+2,1/\varepsilon,Q$ and the sizes of the alphabet, state set, query set and address set. For fixed $a,r,e$, the theorem `Size.inequalities` gives $2^{O(Q\log_2(2+\beta))}N^{O(1)}$ inequalities, including the two directional slacks per address and distance. It assumes $n\ge 2$, $Q\ge 1$, $0<\varepsilon\le1$ and $\beta\le\sqrt{Q}$. It bounds every layout of this form. It does not show that one of them gives the desired approximation.

**A separate header for every position.** Fix the number $e$ of physical layers. For each distance $k<2(m+1)$ there are $1+k$ upward positions, $m+1$ verification positions and $(m+1)^2$ grid positions per layer. [ExpandedPositions](IntervalSums/ExpandedPositions.lean) embeds all these positions in $4e(m+1)^2$ slots at that distance. Each occupied position gets its own short header.

The rough estimate for a fixed number of families would charge $O(\log n)$ for each family. Instead, [ExpandedHeader](IntervalSums/ExpandedHeader.lean) starts with the actual number of bits for a length exponent, $L=\lceil\log_2(\mathrm{digits}(n))\rceil$. The bound

$$
2L(m+1)^3\le L^2+(m+1)^6
$$

charges all the exponents to $O(\log n+(m+1)^6)$ bits for fixed $e$. The boundary cells cost $O((P+m+1)(m+1)^4)$ bits. The hypothesis $P^2\le 9\cdot 2^m$ puts this term within the same overall allowance. [ExpandedRaw](IntervalSums/ExpandedRaw.lean) includes the larger set of names for raw keys. [Size.all_positions](IntervalSums/ExpandedSize.lean) gives the preceding inequality count with $r=4e(m+1)^2$ and constants depending only on $a,e$.

**How do the three lists fit?** Let the source have resolution $q_c=2^a$, and let $q$ divide $q_c$. On grid $2^\ell$ the $j$-th mark has original index $j2^\ell q_c/q$. By [GridFit](IntervalSums/GridFit.lean) all the neighboring tests on the incoming list and the two child lists together need at most

$$
\min\{q/2^\ell,\ 2(K_{t,\ell}+2K_{t+1,\ell})\}
$$

distinct marks. [GridFitAllocation](IntervalSums/GridFitAllocation.lean) reserves the corresponding capacity at $q_c$ before $q$ is chosen. This covers every smaller dyadic $q$ with $t,\ell\le\log_2 q$. It also reserves the full upward capacity and $q_c/2^i$ marks at verification depth $i$. [GridFitPhysical](IntervalSums/GridFitPhysical.lean) subtracts any earlier observation from the available capacity. A separate occurrence may use its whole allowance for verification.

[GridFitProbe](IntervalSums/GridFitProbe.lean) joins the raw panel and all the source lists. [GridDraw](IntervalSums/GridDraw.lean) computes labels on an actual two-child draw. A copied address and its original have the same label. The parent and either child separately have their required product distributions. On deleting the incoming list the remaining labels are functions only of the outgoing addresses and the fixed proxy vector. [GridChoices](IntervalSums/GridChoices.lean) and [GridBatch](IntervalSums/GridBatch.lean) give the resulting local mass identity, including a fixed earlier observation. [GridJoint](IntervalSums/GridJoint.lean) lets a tuple constructor read all the raw and grid answers jointly for any finite law of the address draws. The choice of this law can depend on the local context.

**What remains to round?** [CatalogueSampling](IntervalSums/CatalogueSampling.lean) takes an enlarged acyclic grammar and truthful tree laws. Suppose each expected tuple count is a sum of the allowed list tests with nonnegative payoffs. Then the signed tuple counts are nonnegative and balance holds by linearity. [SignedFlow](IntervalSums/SignedFlow.lean) constructs a single genuine tree law recovering every additive tuple test. This applies when a root cannot be a child, as is proved for the ordinary grammar and every enlargement projecting to it. The comparison of scores still needs a bound for the particular sampler. Matching additive tests alone gives no control over a nonadditive score of the sampled tree.

**Where do the tuple counts come from?** [CatalogueEvents](IntervalSums/CatalogueEvents.lean) enumerates a context and the random choices at a tuple. The constructor can reject inconsistent labels. [CatalogueEdges](IntervalSums/CatalogueEdges.lean) reduces the count identity to three local equalities on each shifted derivation. Forgetting the enlargement must recover the ordinary tuple. The incoming state must use the law of that state, and the sum of the two child tests must use the corresponding child laws. Each equality includes the ordinary occurrence count. Summing over the tree cancels the internal state tests and gives balance. The resulting tree sampler has exactly the counts from the constructors. In [CataloguePlan](IntervalSums/CataloguePlan.lean), the definition of the plan includes the decoding and letter identities. The empty language is covered separately.

**How can one check a shared edge?** Fix a word, a shift and one vector of comparison seeds. At this point all verification observations are deterministic. In [RoleProduct](IntervalSums/RoleProduct.lean) each computation at a tuple has its own random draw. One draw can contain all three lists and both active arguments. Only the draws of different computations are independent.

Write $X_i$ for the draw of computation $i$ and $Y_j$ for the required list at an incident edge. Suppose $Y_j$ can be read as $f_j(X_{\iota(j)})$ and the map $\iota$ is injective on that edge. If each individual readout has the prescribed law, the joint law of the readouts is the product of those laws. [RolePorts](IntervalSums/RolePorts.lean) applies this to each port of the enlarged tuple. The same computation may serve an incoming and an outgoing list because injectivity is checked separately at each port. In particular two labels of the same sampled address must stay in the same random draw.

[RoleEdges](IntervalSums/RoleEdges.lean) averages the resulting identities over the common seed. [RoleContext](IntervalSums/RoleContext.lean) connects a constructor reading the simultaneous labels to the computation draws by checking equality on each positive draw. [RoleAssembly](IntervalSums/RoleAssembly.lean) proves the count identity when an occupied tuple selects a context of its full multiplicity, all other contexts have zero mass and the port restrictions hold. An absent tuple has zero mass in every context. Contexts and draws index terms of the proof. Only the record coordinates are charged to the LP.

[RolePlan](IntervalSums/RolePlan.lean) specializes this construction to the exact shifted turn grammar. [OccurrenceOnce](IntervalSums/OccurrenceOnce.lean) reduces the multiplicity to a zero-or-one indicator in this grammar. At a split the two child spans are disjoint. Along each branch the ordinary order strictly decreases, including every zero arc at height zero. The same tuple therefore cannot occur twice. The seed-dependent construction in [SourceAssembly](IntervalSums/SourceAssembly.lean) allows the type of the verification transcript to depend on the seed. [SourceTurn](IntervalSums/SourceTurn.lean) uses this construction on the actual shifted derivation. It requires a local experiment at each index, a common state law and a realization of the experiment at every occupied tuple. It then supplies the root condition, letter identities and rounding plan.

#### Two active arguments and a shared verification path

Suppose an edge passes a list from a target computation and also carries part of a verification transcript. A test of its state may depend on **both** labels at every address and on every retained verification answer. Checking the marginal law of each label separately would lose this dependence.

[PairAddress](IntervalSums/PairAddress.lean) weights an address by the absolute value of its coefficient in a fixed group. It restricts the group to a half-open interval of physical cuts. Distinct addresses at equal cuts remain distinct. An interval of total weight zero uses a fixed padding value and contributes zero to the weighted identities. [PairDraw](IntervalSums/PairDraw.lean) reads the two labels from the same address. [PairLengths](IntervalSums/PairLengths.lean) splits the parent slots into the copied prefix and the fresh suffix. The child sees the ordered list, with no indication of which slots its parent copied.

[OverlapVerification](IntervalSums/OverlapVerification.lean) represents the observation by names and a sparse record of probes. Restricting this record to a subset agrees with reading that subset directly from the same source and seed. This also holds if the number of walks per pivot changes. At verification depth $i$ there are at most $\max\{0,\lfloor 2^a/2^i\rfloor-1\}$ original requests for a source of resolution $2^a$. [OverlapVerificationRoute](IntervalSums/OverlapVerificationRoute.lean) proves this by counting the strictly interior thresholds. It also checks the probe answers at canonical verifier sites.

[PairTarget](IntervalSums/PairTarget.lean) uses four physical layers for the two grids and two transcripts. Its `batch_mass` is the indicator that the tuple is present and the two guessed observations equal the truthful observations. At a start the full observations determine the complete address-to-label map by [Target.at_start](IntervalSums/PairOverlap.lean). The two arguments can refer to the same physical source.

**Edge equation.** [Target.balanced](IntervalSums/PairBalance.lean) proves the equality of the two unnormalized tests of the shared state. The upper endpoint restricts its transcripts. The lower endpoint reads its own transcripts and uses its own split point and slot order. Both use the same physical sources, policies, cuts, group and occurrence event. The child requests must be subsets of the parent requests. After summing over all transcripts the equality holds for every real test, including on an absent event. Hence it survives any common signed combination of words and shifts. There is no conditioning on a signed mass.

**Independent header choices.** It is enough for the copies of a source to agree on the current word and shift. The two tuples may fill in unrelated data on all the other words in their respective header classes. [SourcePoint](IntervalSums/SourcePoint.lean) restricts an origin to one sample. Equality there identifies the entire subdivision, its seed, all the proxy values and the retained transcript. [Target.balanced_point](IntervalSums/PairPointBalance.lean) uses this equality only on the edge event.

[PairAlphabet](IntervalSums/PairAlphabet.lean) indexes each transcript by its decoded physical header, taken from the finite image of the possible headers. The letter omits the identity of the referring tuple. [Target.across_balanced](IntervalSums/PairHeaderBalance.lean) sums over all short header choices on both sides. Each side picks its own class on every sample. When the two selected sources agree pointwise for each argument, the two sums give the same value for every test of the common letter and ordered list. The event, search policies, address group and cut maps are shared, and the requests are nested. The result concerns one shared edge.

[PairAddressRealize](IntervalSums/PairAddressRealize.lean) checks a genuine occupied split of the decorated grammar. [PairAddressUnary](IntervalSums/PairAddressUnary.lean) handles both orientations of a gap. [PairTerminalDepth](IntervalSums/PairTerminalDepth.lean) handles a computation that ends at its last scheduled depth or earlier at height zero. Other computations may continue. The terminal computation sends no list to either child.

#### Simultaneous computations

Each argument can be absent, local or in the adjacent block. Excluding the empty pattern gives eight patterns. [PatternRoles](IntervalSums/PatternRoles.lean) injects active requests into twelve copies of each grid coordinate. [PatternRolesPlacement](IntervalSums/PatternRolesPlacement.lean) uses sixteen copies to keep a pair of labels even for one-sided patterns. The spare label there is ignored. The depth and grid index are part of the coordinate. The pattern and the side distinguish coincident sources.

[PatternRolesTurns](IntervalSums/PatternRolesTurns.lean) constructs the injection from each incident state's computations to the local computations on an occupied tuple. [PatternRolesPair](IntervalSums/PatternRolesPair.lean) proves that the physical address law at that state uses the same group. These statements use the supplied query levels and pattern assignment. They allow the edge to forget the earlier target root.

[Watch.mass](IntervalSums/PatternRolesWatchMass.lean) selects one truthful transcript for all installed verification occurrences at once. The verification positions are disjoint from the grid positions. [Watch.shared](IntervalSums/PatternRolesWatchTransfer.lean) restricts the entire vector of observations given compatible origins and nested requests. [Watch.tied](IntervalSums/PatternRolesWatchStart.lean) predicts a paired record from full observations, also when both arguments use the same observation. [Watch.card](IntervalSums/PatternRolesWatchSize.lean) bounds the number of transcripts by the allocated verification and upward budgets.

[SourceInstall](IntervalSums/SourceInstall.lean) puts these experiments into one catalogue. Its theorem `Installation.same_layout` allows all grid and verification policies to change while the sites, physical origins, headers, scopes, seeds and raw data stay fixed. The occurrence assignment itself must still work for every objective. [PatternRolesRealize](IntervalSums/PatternRolesRealize.lean) needs only a match of the individual symbol probabilities at each port to derive the joint state law.

**Choosing the objective after fixing the layout.** [PatternRolesReserve](IntervalSums/PatternRolesReserve.lean) reserves every role allowed by the distance table and height. [SourceSelect](IntervalSums/SourceSelect.lean) reads only the roles needed by an objective. Unused positions retain their own cell inputs. The theorem [Supply.schedule_layout](IntervalSums/SourceReserve.lean) allows different schedules with the same distances at the tuples, including different address weights and patterns. It holds for a fixed supply of sources, verification routes, short header selection and raw data.

**What determines the physical source?** [BlockCoordinates](IntervalSums/BlockCoordinates.lean) uses the coordinate of the relevant query height at each position. The weighted version counts both anchors of every query with their multiplicities. At zero mass or in the physical case it uses the physical cut. The reference cut may lie in either block of a touching pair. The two blocks may also coincide. In all cases the longer of the two spans determines the scale.

[Placement.point_eq](IntervalSums/BlockOrigin.lean) constructs and compares canonical subdivisions from these blocks. The two positions may use different local references, relative heights, orientations and short codes. They need the same distance, source block, coordinate function, common span and seed. [BlockSupply](IntervalSums/BlockSupply.lean) builds an installation from such a placement and the verification routes. At a tuple of nonzero mass, its grid values and transcript components agree with the canonical block readings wherever a block is supplied.

#### From a shifted word to the physical sources

Fix an accepted word and a shift. A tuple that occurs with a turn label represents an occupied node of a single rank tree. [CanonicalOccurrence](IntervalSums/CanonicalOccurrence.lean) identifies its block even across a gap. A continuation of the path at height zero has no turn label and contributes no second node. [CanonicalCuts](IntervalSums/CanonicalCuts.lean) identifies the first and last cuts and the split, and [CanonicalMemory](IntervalSums/CanonicalMemory.lean) recovers the remembered turns of the block.

For a pair of adjacent occupied blocks, [RankArms](IntervalSums/RankArms.lean) proves that the two physical boundaries at their interface stay fixed until the meeting. This works with repeated ranks. At the meeting the split gives the reference cut. [ArmReferences](IntervalSums/ArmReferences.lean) checks the references on both arms. For each distance and step, the side of the source and the side of the current arm distinguish at most [four positions](IntervalSums/ArmSlots.lean), including the return paths. On the way down to a verifier, the source is the unique ancestor at that depth. The target is this block or a neighbor. Hence [three positions](IntervalSums/DownSlots.lean) suffice at a fixed distance and depth. [NodeRoutes](IntervalSums/NodeRoutes.lean) fits both families into the same four layers, in separate rows disjoint from the target grids.

[NodeBlocks](IntervalSums/NodeBlocks.lean) assigns a block to every such path. [NodeGrid](IntervalSums/NodeGrid.lean) fills every grid position whose indicated source is occupied, using the target itself for an unused argument. [NodePlacement](IntervalSums/NodePlacement.lean) identifies the resulting physical records. The test for enabling a verification position uses the tuple and its short headers. [BlockRoutes](IntervalSums/BlockRoutes.lean) obtains the requested thresholds from the depth and remembered turns.

[Physical.linked](IntervalSums/TurnEdge.lean) compares a labelled parent and child in the actual shifted derivation. Fix their selected header classes and a common seed. For every linked role, either argument and every distance, the two grid entries for an indicated occupied source give the same physical point. This uses [GridEdge](IntervalSums/GridEdge.lean) and allows the reference cut and encoded header to change.

[Physical.install](IntervalSums/TurnInstallation.lean) installs all positions on the shifted grammar for positive word length. With the raw inputs and coordinate system fixed, changing the verification and grid search policies preserves the layout. Its theorem `covered` identifies the turn memory and locates every prescribed verification path at each labelled context of nonzero mass.

#### Certified groups on a grid edge

A tuple must decide which argument to use without seeing the header chosen by its parent. [GridDecoded](IntervalSums/GridDecoded.lean) reads the endpoint cells of the indicated source from the local short header. The result is empty exactly when the corresponding block is missing. For a fixed side and source type, [GridOffers](IntervalSums/GridOffers.lean) shows that a single representative has the same cells as every actual grid using that source. This includes the case in which both copies find no source.

[GridSelect](IntervalSums/GridSelect.lean) tests each anchor against the local block and the appropriate neighbor. It discards resolution one, and disables the neighboring comparison in the absence of a distance record. [Cuts.chosen_source](IntervalSums/GridOffers.lean) proves that a selected block is occupied and contains the anchor. [CertifiedPolicy](IntervalSums/CertifiedPolicy.lean) assigns a search weight to every certified incidence at the given height. A singleton pools both anchor directions. A neighbor uses just the indicated direction. Tied anchors keep their multiplicities.

Take a labelled parent and child in the same shifted derivation, each with its own selected header. With at least $m+\mathrm{cap}(m)$ remembered turns, [Physical.certified_edge](IntervalSums/CertifiedRouting.lean) proves agreement of the two address groups at each inherited height. Both endpoints compute their own patterns. For arbitrary signed address coefficients, restricting the parent's group to the child's span gives the child's address law, including when its total weight is zero. Both grid search policies agree for any fixed assignment of query weights. [GridGroup](IntervalSums/GridGroup.lean) gives a separate restriction lemma that needs pattern agreement only inside the child span.

With a common seed, `Physical.live_linked` also proves equality of the physical points for **both** arguments of every live child computation. The local certification supplies the occupied neighbor required by `Physical.linked`. [ReservedCode](IntervalSums/ReservedCode.lean) deduces equality of the full map from addresses to pairs of marks. At a start the forecast determines this map.

#### Recovering the list at a start

[DistanceMeet](IntervalSums/DistanceMeet.lean) reads the first meeting of two neighbors from a positive distance in the remembered turns. [Physical.live_source](IntervalSums/LiveSource.lean) proves that each live argument uses the target block itself or an occupied neighbor at precisely that distance. This includes the target heights inherited by descendants.

[StartPath](IntervalSums/StartPath.lean) identifies one fixed verification position for each starting argument. A local block uses the depth-zero descending position. A neighbor uses the returning arm. [StartVector](IntervalSums/StartVector.lean) compares the two physical descriptions and search policies. This determines all proxy values from a full observation at that position.

[Physical.forecast_value](IntervalSums/TurnStart.lean) applies to every live start of the installed catalogue at every context of nonzero mass. The forecast reads only the tuple, the context and the chosen weights. It works simultaneously for every word and shift contributing to this context. It also recovers the padded side. [Physical.installed_fixed](IntervalSums/GridWatch.lean) proves that changing the search weights leaves the layout unchanged.

#### Transport of the verification observations

[ArmTransfer](IntervalSums/ArmTransfer.lean) moves an arm one step toward the meeting or changes arms at the meeting. In both operations the two local descriptions decode the same source, target, height, distance and search policy. [ArmTransferWatch](IntervalSums/ArmTransferWatch.lean) proves agreement of the forecasts in both directions. At the source, [SourceSwitch](IntervalSums/SourceSwitch.lean) identifies the full observation on the upward arm with the depth-zero observation on the descending route.

[DownTransfer](IntervalSums/DownTransfer.lean) locates the parent of a descending visit and proves the corresponding restriction of its observation. [DownTransferWatch](IntervalSums/DownTransferWatch.lean) shows that the enabled slots of the local context are precisely the slots of actual paths. [Physical.down_edge](IntervalSums/DownTransferEdge.lean) recovers each positive-depth verification entry of a child from its parent transcript in the installed catalogue. Both contexts must have nonzero mass on the same word and shift and use a common seed.

[ArmTransferEdge](IntervalSums/ArmTransferEdge.lean) gives the analogous statements for both arms, their meeting and the change to the descending route. The converse matters when a tuple of a new tree comes from a different sample. [DownPresenceTrace](IntervalSums/DownPresenceTrace.lean) and [ArmPresenceTrace](IntervalSums/ArmPresenceTrace.lean) show that a fixed parent observation determines which inherited slots are present at the child, their boundary cells and all their enabled traces. The two child tuples can use different alphabets.

#### What can survive a join?

[SharedObservation](IntervalSums/SharedObservation.lean) partitions samples by all tests that can be read locally at every incident tuple. [AnnotatedExperiment](IntervalSums/AnnotatedExperiment.lean) places the class and the common seed next to a random list. These annotations are used for sampling. They add no variables to the signed formulation. [TurnObservation](IntervalSums/TurnObservation.lean) reduces preservation of a reflexive, transitive relation on observations to preservation across a common parent. The source case follows from uniqueness of the occupied tuple in [StateOnce](IntervalSums/StateOnce.lean).

[ReservedPorts](IntervalSums/ReservedPorts.lean) injects each state's potential lists into distinct computations at an incident tuple. [ReservedDraw](IntervalSums/ReservedDraw.lean) realizes these computations together and gives the distribution of each incoming and outgoing list. A disabled list displays the empty symbol regardless of its parameters. [ListEnvelope](IntervalSums/ListEnvelope.lean) permits two different address sampling procedures when they agree on all averages.

[InheritedNotes](IntervalSums/InheritedNotes.lean) proves that the common observation retains the enabled slots, boundary cells and traces of both arms before the meeting and every descending route at positive depth. This applies when the samples at the endpoints of a join differ. [AnnotatedTurn](IntervalSums/AnnotatedTurn.lean) attaches the observation and seed to every incident state in the tuple plan. Equal states of two positive local draws give equal observations and seeds.

#### Which list law does the state use?

[PortAddress](IntervalSums/PortAddress.lean) uses the grammar's port order. A split divides the interval at its pivot. A unary transition sends the whole interval to its left port, even when the sole child is geometrically on the right. [CommonList](IntervalSums/CommonList.lean) defines the law at a state by its unique occupied source tuple. Missing and zero-weight groups return an empty list.

[Physical.portList_avg](IntervalSums/PortList.lean) proves equality of the averages of every test of a reported list and the common law. For a child, the two groups are identical. If the total on the child's interval is positive, the two functions marking the addresses agree. Otherwise the list is empty on both sides. [RawParallel](IntervalSums/RawParallel.lean) permits a local experiment to retain answers from the raw panel in its private data while keeping its port laws.

[Physical.list_matches](IntervalSums/ListRouting.lean) verifies all ports of a tuple in a single experiment. [InstalledRun](IntervalSums/InstalledRun.lean) supplies a realization at every occupied local key. For an ordinary tuple that never occurs we use a test of zero mass. No incidence equations are assumed.

[Physical.listPlan](IntervalSums/InstalledPlan.lean) combines the list experiments and deterministic observations into one law on accepted trees for every accepted word and shift. The construction takes arbitrary signed address weights, comparison weights, a raw panel, a choice of private output and a tuple score. It requires positive length, a scale reduction and at least $m+\mathrm{cap}(m)$ remembered turns. Theorem `listPlan_total` computes the expectation of any additive test by summing the local experiments and averaging over the shared seed. This also applies to tests of the private data.

[NotedSampler](IntervalSums/NotedSampler.lean) gives both directional shift inequalities for the resulting signed sampler and a local witness for every tuple used with positive probability. [ListAccess](IntervalSums/ListAccess.lean) reads an individual role from two equal states. If the gate is open, both endpoints see the same parameters, addresses and marks. [JoinedVerification](IntervalSums/JoinedVerification.lean) proves that a parent observation restricts to the child's verification trace even when the two tuples have different witnesses. For the arms, this also preserves the forecast vector.

[PacketWitness](IntervalSums/PacketWitness.lean) recovers a shifted word witnessing all the saved data of a tuple with positive count in a positive sample. Its transcript, ordered records and raw output are truthful for this one witness. [PacketJoin](IntervalSums/PacketJoin.lean) compares adjacent packets with possibly different witnesses. The common state identifies the ordered list entries, seed and observation. [JoinedGroup](IntervalSums/JoinedGroup.lean) and [PacketGroup](IntervalSums/PacketGroup.lean) show that the observation retains the entire address group and both search policies at inherited heights. This includes addresses that were never drawn.

#### From local observations to estimates

**Which data can we retain when testing a copy?** [PatternRolesDelete](IntervalSums/PatternRolesDelete.lean) proves that the selector for one computation is independent of every test of the two outgoing states together at a fixed tuple and verification context. The test can couple the roles. [RoleFixed](IntervalSums/RoleFixed.lean) transfers the factorization to the tree when the choices in a group use the same selector law. The proof sums over contexts and averages over seeds before any division.

[SavedDraw](IntervalSums/SavedDraw.lean) stores the local key, all draws and all decoded records together with the private output. A selector can be read back at its original key. [ProbeDeletion](IntervalSums/ProbeDeletion.lean) proves the factorization while allowing extra raw probes and the state annotations. [ListPlanFixed](IntervalSums/ListPlanFixed.lean) lifts such an identity from occupied experiments to the plan after both seed and shift averaging.

[PacketFixed](IntervalSums/PacketFixed.lean) takes the key to be the local tuple, seed, header and verification transcript together with both outgoing states. At this key, the selector of each individual role has the prescribed law. [PacketCopy](IntervalSums/PacketCopy.lean) proves the copying identity for a positive group of a feasible signed table at a tuple admitting an occupied witness. For a nonterminal role, the weighted mean of any slot scores on the two children and their mean on the copied slots have equal expectation.

[PacketSeed](IntervalSums/PacketSeed.lean) checks that the same seed is used throughout a sampled tree. [ProbeStart](IntervalSums/ProbeStart.lean) identifies the conditional ordered list at a live start with an independent sample from the address law marked by the local forecast. The factorization is proved before dividing by the mass of the local key. At a later shortening one needs less. [PacketDiscard](IntervalSums/PacketDiscard.lean) proves invariance of the ordered array under every permutation, even after attaching a continuation of the sampled tree. The continuation itself may depend on the array.

[PacketTerms](IntervalSums/PacketTerms.lean) recovers a witness from any nonzero signed tuple mass. Thus every positive group meets the occurrence hypothesis in the copying identity. [PacketPartition](IntervalSums/PacketPartition.lean) identifies the child weights at actual joins. Multiplying the probability of choosing a side by the weight at the parent gives exactly the child's weight. A missing side has weight zero. This also covers zero total weight.

[PacketInitial](IntervalSums/PacketInitial.lean) and [PacketShorten](IntervalSums/PacketShorten.lean) give the expected absolute error at a fixed location for a bounded family of continuations whose values depend on monotone labels. Both estimates allow a continuation chosen after seeing the sample. With amplitude $2^{\ell+1}/q$, the charge at depth $t$ in band $\ell$ is at most $24W_u/(q(t+1)^{3/2}(\ell+1)^{3/2})$. The shortening uses at least half the slots and costs zero if all survive. The numerical sum for one start and all depths and bands is at most $288W/q$ when each depth has total weight at most $W$.

**When can we average over the comparison seed?** [SignedLocations](IntervalSums/SignedLocations.lean) computes the expected sum of any function of a saved location as a signed sum of truthful occurrences. [SeedAverage](IntervalSums/SeedAverage.lean) allows a fresh uniform average in each summand if its other arguments are fixed as the seed varies at each truthful occurrence. The ordinary tuple and short header have this property. The sampled tree as a whole may depend on the seed.

**How much do the list operations cost together?** [PacketLabels](IntervalSums/PacketLabels.lean) uses signed differences of adjacent grids. The continuation is a monotone function of the target cut. [PacketLabelsGrid](IntervalSums/PacketLabelsGrid.lean) sums the bands for two ordered proxy vectors. [PacketLabelsRank](IntervalSums/PacketLabelsRank.lean) splits the target label into an offset from recent turns and a residual rank in the current block.

[PacketCancellation](IntervalSums/PacketCancellation.lean) fixes the two outgoing states and both subtrees. Each slot can have an arbitrary score determined by this information and the location. Summing the copying error over all occurrences gives expectation zero. [PacketErrors](IntervalSums/PacketErrors.lean) sums the absolute estimates using the coarser key without the outgoing states. [RoleAverages](IntervalSums/RoleAverages.lean) justifies the two groupings for one and the same law.

[PacketBudget](IntervalSums/PacketBudget.lean) charges each pattern once at its start. The unused allowance at a parent pays for the children because the address weights partition on each edge. [Physical.packet_renewal](IntervalSums/PacketRenewal.lean) therefore bounds the absolute expected sum of the three errors by the expected sum of $288W_o/q$ over target starts. It allows arbitrary monotone continuations selected at each subtree and arbitrary payments to the child slots. [PacketTransfer](IntervalSums/PacketTransfer.lean) gives the payment identities on a unary node and a split, accounting for the order of the child's list.

**Does a copied address keep its score?** [PacketTransferSupport](IntervalSums/PacketTransferSupport.lean) checks that a selector at a positive-weight computation picks an existing side of positive weight. Its address lies in both physical intervals. [PacketLabelsLocal](IntervalSums/PacketLabelsLocal.lean) reconstructs the target label from just the subtree and the suffix of turns. For a cut in that subtree it equals the bucket of the sampled rank. Hence the two labels evaluated on the matched pair agree, as proved in [PacketCopyGeometry](IntervalSums/PacketCopyGeometry.lean). [PacketBandValue](IntervalSums/PacketBandValue.lean) expresses all three errors in terms of actual slot scores.

**What do the list errors sum to?** [PacketEntry](IntervalSums/PacketEntry.lean) averages each starting band over its full address group. [PacketLabelsExit](IntervalSums/PacketLabelsExit.lean) evaluates the sampled list at a stop from just the tuple. Either the physical block has height zero or the suffix of turns already fixes the target label. [PacketSelected](IntervalSums/PacketSelected.lean) proves that a retained slot and the selected child slot have the same value. By [PacketPaymentsTree](IntervalSums/PacketPaymentsTree.lean) the intermediate payments cancel on every tree.

Thus [PacketTelescope](IntervalSums/PacketTelescope.lean) identifies the sum of errors pointwise with the terminal score minus the starting population score. [Physical.packet_replacement](IntervalSums/PacketReplacement.lean) proves the $288W_o/q$ bound for this difference in expectation under the signed sampler. At this stage the scores cover the adjacent grid differences. The zero-source value in the manuscript is accounted for separately.

**How large is the total charge?** [PacketPopulation](IntervalSums/PacketPopulation.lean) sums the adjacent grids of both source arguments to a single difference at the actual target label. [PacketIncidenceMean](IntervalSums/PacketIncidenceMean.lean) uses the shift inequalities at the target cut. The singleton and the two directions contribute at most $9/2^m$ in expectation per unit of absolute address weight. Thus [Physical.packet_proxy_bound](IntervalSums/PacketProxyBound.lean) bounds the absolute difference of the expected scores by $2592 \cdot 2^{-m}\sum_z |w_z|$.

**Where are the source coordinates checked?** [PacketVerifierSource](IntervalSums/PacketVerifierSource.lean) replays the comparison policy on the decoded coordinates of a verified source. [PacketTariffTree](IntervalSums/PacketTariffTree.lean) separately transports any fixed address payment from the starting block to its stops without a sampling charge.

**What does a whole tuple pay?** [PacketZeroExit](IntervalSums/PacketZeroExit.lean) proves that the stored suffix fixes the bucket of every cut in a stopped block. [PacketZeroEntry](IntervalSums/PacketZeroEntry.lean) assigns the zero-source contribution to band zero if present, or pays it immediately at resolution one. [PacketScore](IntervalSums/PacketScore.lean) restores the baseline on every address, including inactive patterns. The resulting [Physical.packet_score_bound](IntervalSums/PacketScoreBound.lean) compares the expected additive tuple score with the full proxy payoff using the same $2592 \cdot 2^{-m}\sum_z |w_z|$ bound.

**Where is a requested mark checked?** [PacketVerifierTree](IntervalSums/PacketVerifierTree.lean) places all the packet witnesses in the geometry of the projected tree. Starting at an enabled descending route, [PacketVerifierPath](IntervalSums/PacketVerifierPath.lean) follows the requested mark in that tree, preserving its request and the restrictions of the transcript. [PacketVerifierTerminal](IntervalSums/PacketVerifierTerminal.lean) and [PacketVerifierCoordinates](IntervalSums/PacketVerifierCoordinates.lean) prove that the local witness at termination gives the sampled mark and its coordinate.

**How are both anchors handled?** [TurnRead](IntervalSums/TurnRead.lean) reads the last $K$ turns at any physical cut by an additive tuple test. Exactly one occupied block contributes, even on a path of zero contributions. [TurnReadExact](IntervalSums/TurnReadExact.lean) constructs the turn annotation for every accepted word and shift. The annotation multiplies the ordinary tuple bound by at most $(2^K+1)^3$. [TurnReadLaw](IntervalSums/TurnReadLaw.lean) obtains both shift bounds for all cuts from a single sampler on this grammar when the signed tuple counts are nonnegative.

For the proof, a prefix of $i$ random bits has probability exactly $2^{-i}$ on every word. To get a directional record we may have to subtract the mass of one longer prefix. At the top of the tree that longer prefix can use a bit beyond the uniform shift. Its mass is still nonnegative because the same test can be read from a genuine sampled tree. [SignedAnchor](IntervalSums/SignedAnchor.lean) formalizes this argument. [CatalogueTurns](IntervalSums/CatalogueTurns.lean) transfers it to the sampler made from local choices whenever the decorated derivation has the correct shifted ranks and turn updates. No extra inequalities per anchor are needed for this transfer.

**When does a copy have the right law?** Fix the ordinary tuple, all outgoing states and the observations needed for verification. Sum out the incoming labels. If the retained data at each truthful word are then independent of the selector and the fresh incoming addresses, [SignedCopy](IntervalSums/SignedCopy.lean) gives an identity before conditioning. The expectation of a selector test on this group is the group mass times its prescribed expectation. This identity survives signed combinations, even when some words never visit the group. Divide only after combining the counts and only at groups of positive mass.

[SignedLists](IntervalSums/SignedLists.lean) carries a common starting law and exchangeability at a shortening through the signed combination and the sampling of descendant trees. The laws at a shortening may depend on the truthful word. Given the local sampling hypotheses, [SignedReplacement](IntervalSums/SignedReplacement.lean) compares the sum of terminal scores with the intended computation on the projected tree. The bound uses the same law that decodes the word in the rounding plan. Its cost is the expected sum of the charges at starts and shortenings.

At one source, [JointSourceRaw](IntervalSums/JointSourceRaw.lean) extracts the one- and two-mark tables, and [SignedSource](IntervalSums/SignedSource.lean) proves the single-mark identities across seeds. [SignedLoss](IntervalSums/SignedLoss.lean) bounds the signed expectation of the actual weighted mismatches, averaged over the seeds, by $2(\sum_x s_x)\mathrm{Grid.total}(\alpha)$ when the joint records at that source are nonnegative at every seed. Its theorem `observable_gap` permits a word-dependent multiplicity. Applying it still requires showing that the corresponding source records are visible in the chosen LP.

A general criterion is [Program.approximation](IntervalSums/CatalogueRound.lean). It is a **conditional criterion**. One must give a single layout and reported scores, bound the error on each truthful word, and supply a plan for each signed objective. The plan must realize the tuple counts by the list tests and account for the letters exactly. Its two estimates bound the loss from the reported score to the additive terminal score on signed combinations and from that score to the sampled word. [SignedRounding](IntervalSums/SignedRounding.lean) then recovers the exact letter marginals. Separation gives the two inclusions for this same LP even when the sampling plan depends on the objective.

### Matching the sampled tree to the interval computations

[PacketExactTargets](IntervalSums/PacketExactTargets.lean) identifies a unique target node for each address, including repeated cuts. [PacketExactCharge](IntervalSums/PacketExactCharge.lean) compares the score with exact common-grid anchor labels to the decoded word. Its estimate keeps an explicit term for wrong or missing anchor selections.

[PacketArmCross](IntervalSums/PacketArmCross.lean) follows each enabled returning arm to its neighboring source at the original height. The seed, two scale exponents and prediction match at the endpoints. [PacketMarkFlow](IntervalSums/PacketMarkFlow.lean) proves conservation of any test unchanged along a descending threshold route. [PacketMarkEdge](IntervalSums/PacketMarkEdge.lean) proves that the endpoints, leaf name, seed and originating block index agree on those edges.

**Do the predicted positions belong to the sampled tree?** [PacketExactEnabled](IntervalSums/PacketExactEnabled.lean) recovers the presence of a retained neighboring block from the truncated gaps. [PacketVerifierPrediction](IntervalSums/PacketVerifierPrediction.lean) identifies both predictions at a live start with the comparison procedure on the sampled pair of blocks. [PacketVerifierPayoff](IntervalSums/PacketVerifierPayoff.lean) applies this to the total proxy score. The selection of the active arguments is still explicit in this formula.

**Can the comparison analysis use a fresh seed?** [PacketMarkData](IntervalSums/PacketMarkData.lean) evaluates a test of the actual source mark at its verifier using only the local tuple. By [PacketMarkNameFixed](IntervalSums/PacketMarkNameFixed.lean) the leaf in this observation is fixed when the comparison seed changes on a truthful input. [Physical.packet_mark_average](IntervalSums/PacketMarkAverage.lean) therefore permits averaging over a fresh seed for the joint observation of one mark, its leaf, header and endpoint cells. The test can be restricted by a multiplier preserved along the route. [PacketPolicyGate](IntervalSums/PacketPolicyGate.lean) proves this preservation for the selected distance.

[Origin.grouped_charge](IntervalSums/PacketRiskGroup.lean) uses just these single-mark identities. It bounds the expected weighted mismatch by twice the expected total of the policy weights and permits the header, comparison policy and endpoint cells to vary.

**How much can all comparisons cost?** [PacketPairFresh](IntervalSums/PacketPairFresh.lean) applies the single-mark identity to each selected pair. [PacketPolicyMean](IntervalSums/PacketPolicyMean.lean) sums the policy weights over the scales. [Physical.packet_pair_bound](IntervalSums/PacketPairBound.lean) bounds the expected weighted disagreements, with each source divided by its own resolution, by $72 \cdot 2^{-m}\sum_i |\alpha_i|$.

[PacketRankValue](IntervalSums/PacketRankValue.lean) recovers the active arguments from the decoded ranks alone. The sampled proxy value is now a sum over addresses depending only on those ranks and the common seed. [PacketExact](IntervalSums/PacketExact.lean) bounds the error of the exact descriptions by the scale error, the penalty for crossing a boundary and the mass of missing endpoints.

**How much do the exact descriptions lose?** [PacketExactMean](IntervalSums/PacketExactMean.lean) averages the missing mass over the shifts. [Physical.packet_exact_bound](IntervalSums/PacketExactSample.lean) combines this with the boundary contribution and proves
$$
\left|\mathbb E\langle w,F(X)\rangle-\mathbb E\,\mathrm{exactScore}(w,T)\right|
\le (3\varepsilon/8+6180\cdot 2^{-m})\lVert w\rVert_*.
$$
Here $X$ is the decoded word. [PacketExactParameters](IntervalSums/PacketExactParameters.lean) verifies the choice between the weighted and physical regimes.

[PacketRawWeighted](IntervalSums/PacketRawWeighted.lean) separates two kinds of error. Replacing the predicted source labels by raw counts costs the comparison mistakes, which [PacketCharge](IntervalSums/PacketCharge.lean) relates to the sum over block pairs. Replacing the raw counts by exact ones costs the ambiguities. Both estimates have an additional rounding term.

**What changes when the input is fixed?** [PacketTruthful](IntervalSums/PacketTruthful.lean) gives each occupied packet the same witness. [PacketTruthfulRank](IntervalSums/PacketTruthfulRank.lean) then identifies the projected tree and all ranks with those of the given word and shift.

[PacketTrueFlow](IntervalSums/PacketTrueFlow.lean) conserves each address price down the tree. [PacketTrueTest](IntervalSums/PacketTrueTest.lean) proves that a terminal list gives the population price in expectation. [Physical.true_score_avg](IntervalSums/PacketTrueScore.lean) therefore evaluates the entire additive objective at a fixed word and shift as the uniform seed average of the proxy payoff.

#### The two estimates for the long-word LP

**From the sampler to the decoded word.** The constants for [list replacement and comparison](IntervalSums/PacketRawScore.lean), [ambiguity](IntervalSums/PacketAmbiguitySample.lean) and [exact labels](IntervalSums/PacketExactSample.lean) are respectively $2754$, $3090$ and $6180$. Their sum is $12024$. For the sampler of any normalized signed representation, [Physical.packet_estimate_bound](IntervalSums/PacketEstimateBound.lean) gives
$$
\left|\mathbb E\,\mathrm{score}(T)-\mathbb E\langle w,F(X)\rangle\right|
\le (3\varepsilon/8+12024\cdot 2^{-m})\lVert w\rVert_*.
$$
[Physical.packet_estimate_second_at](IntervalSums/PacketEstimateAt.lean) checks that $2^m\varepsilon\ge 96192$ suffices for the allocated error $\varepsilon\lVert w\rVert_*/2$.

**From the projection to the sampler.** [Program.augmented_approximation](IntervalSums/PacketAugmentedApprox.lean) permits extra nonnegative columns fixed for every objective. [PacketSignedEstimate](IntervalSums/PacketSignedEstimate.lean) tests both arguments jointly at each address. [PacketSignedCost](IntervalSums/PacketSignedCost.lean) limits the charges on a single anchor to the source itself and one neighboring block. The [sum over sites](IntervalSums/PacketSignedSitesSum.lean) and the [budget for the common shifts](IntervalSums/PacketSignedBudget.lean) give [Direct.signed_loss](IntervalSums/PacketSignedFirst.lean), at most $162\cdot 2^{-m}\lVert w\rVert_*$.

**One formulation.** [Physical.packet_both](IntervalSums/PacketBoth.lean) uses these estimates for every signed objective, with the same supplemental columns and projection. [Physical.joint_linear and Physical.joint_approx](IntervalSums/PacketForm.lean) give the equations and both inclusions. The projection preserves letter marginals exactly. The argument does not require the automaton to accept a word.

## The approximation argument for Theorem 4

Start with [Optimization.lean](IntervalSums/Optimization.lean). The theorem `Optimization.rounded_optimization` chooses one numerical reduction for an instance and an accuracy. For every choice of objective it gives a maximizing pair consisting of a word and a permitted rank assignment. The theorem `Optimization.Feasible.approximation` applies to **any** such maximizing pair.

Positions are indexed from zero. Cut $t$ follows $t$ positions. For a finite alphabet $A$, a word has type `Fin n → A`. The transition predicate can disallow any letter at any layer. Distinct arcs can have distinct letters. The set of queries is finite and nonempty. The set of addresses may be empty. Every score has a real-valued extension to the plane and is constrained only on the unit square. See [Model.lean](IntervalSums/Model.lean).

A feasible pair consists of an accepted word and the ranks decoded from a split tree that passes the local gap checks. The optimization domain includes trees that have no exact shift representation. This distinction matters because a solver can choose any permitted tree.

### Where the error goes

Write $q_0=2^m$, with $m$ the smallest nonnegative integer for which $2^m\varepsilon\ge 2^{19}$. The algorithm applies the numerical reduction at accuracy $\varepsilon/2$.

| Step | Checked statement | Entry point |
| --- | --- | --- |
| Change of units | All words admit every exact shift. Every permitted tree has score error at most $3\varepsilon/16$ at each address. | [Scale.checked_reduction](IntervalSums/CheckedReduction.lean) |
| Count thresholds | The two outer marks test membership. The count inside a block recovers the floor of its scaled rank offset. Each mark can be verified by following one path. | [Marks.Block.count_eq and verify](IntervalSums/Marks.lean) |
| Evaluate corrections | The left, right and joint terms may use different meetings. A directional penalty pays for all three errors, including omitted terms. | [Full.value_dist](IntervalSums/Full.lean) |
| Construct the patterns | Decoding a slot gives the candidate blocks. Every retained correction occurs exactly once in the unrounded evaluation. | [Geometry.layout_correct](IntervalSums/Geometry.lean) and [Rounding.Layout.value_exact](IntervalSums/Slot.lean) |
| Round mark positions | The aggregate error is at most $57600W/q_0$ for every tree. | [Rounding.evaluation_bound](IntervalSums/Rounding.lean) |
| Choose a comparison tree | Every word has a permitted tree with penalty at most $324W/q_0$. All its addresses use the same shift. | [Scale.Certified.good_tree](IntervalSums/CheckedReduction.lean) |

Let $g$ be the estimated objective before deducting the penalty $P$. The theorem `Optimization.Feasible.sandwich` gives

$$
\lvert f(x)-g\rvert \le P + \left(3\varepsilon/16 + 57600/q_0\right)W .
$$

Maximize $g-P$. For the chosen tree, deducting the penalty cancels the possible overestimate. For a competing word, use the tree with small penalty. The latter penalty is paid twice. Consequently the loss is at most

$$
\left(3\varepsilon/8 + (2\cdot57600+2\cdot324)/q_0\right)W
\le \varepsilon W .
$$

The last comparison is [penalized_comparison](IntervalSums/Penalty.lean). No division by $W$ is needed.

### Supporting results

- [Scale](IntervalSums/Scale.lean) and [ScaleRanks](IntervalSums/ScaleRanks.lean) shorten gaps between scales and round contributions to integers. With accuracy $\eta$, the height is bounded by $\lceil\log_2 n\rceil + |I|\lceil\log_2\lceil 8n/\eta\rceil\rceil$ for query set $I$.
- [Truncation](IntervalSums/Truncation.lean) proves that the stored leading digits are the exact truncations of the boundary distances. [TreeRanks](IntervalSums/TreeRanks.lean) recovers ranks from the split positions. Together with the preceding step this gives Lemma 14.
- [Corrections](IntervalSums/Corrections.lean) bounds the three corrections and shows when they vanish. [Shift](IntervalSums/Shift.lean) counts directional records and relates them to least common ancestors. [RankData](IntervalSums/RankData.lean) derives simultaneous error bounds.
- [Blocks](IntervalSums/Blocks.lean) constructs the physical intervals of occupied rank blocks. [PatternIndex](IntervalSums/PatternIndex.lean) uses 24 of the 96 available slots. Two choices locate the central block relative to the split, each anchor has two choices, and there are three correction types.
- [Grid](IntervalSums/Grid.lean) charges a reversed test to an entire coordinate increment. The rounding proof of Lemma 15 counts changed membership and internal tests separately, then sums by meeting, distance and height.
- [Distribution](IntervalSums/Distribution.lean) proves the per-address expected error bound $324/q_0$ before rounding positions under **any finite distribution** satisfying the directional shift inequalities. This is one ingredient for the LP.

## The finite dynamic program

The entry point is [Compact.compact_dp](IntervalSums/Compact.lean). It gives the table, a bound on tuple visits, an equivalence for infeasibility and the additive guarantee. The same change of units is chosen before the signed objective. The witness has at most $(n+1)(H+2)$ nodes.

### From the ordinary grammar to prices

1. [OrdinaryLP](IntervalSums/OrdinaryLP.lean) proves that the ordinary grammar generates exactly the accepted words with permitted split trees. It stores two physical cuts, two automaton states, the height and two truncated gaps. A path of zero arcs at a leaf consumes one letter at a time.
2. [BlockFold](IntervalSums/BlockFold.lean) identifies each occupied dyadic rank interval with a subtree. The price of a block can depend on that subtree. [Turns](IntervalSums/Turns.lean) charges the directional penalty using only the recent turns.
3. [Relative](IntervalSums/Relative.lean) decodes a pattern without knowing the absolute rank origin. [LocalValue](IntervalSums/LocalValue.lean) shows that the origin cancels in both clipped answers. If the proposed block is vacant, the endpoint searches coincide, so membership fails.
4. [Prices](IntervalSums/Prices.lean) and [Readout](IntervalSums/Readout.lean) show that the sum of the local charges, letter payments and constant base values equals the rounded penalized objective on every permitted tree, including trees whose height is below the distance cutoff.

### Which information crosses an edge?

The cell indices in a list are nondecreasing. At depth $i$ inside a candidate block, at most $q_k/2^i+1$ entries remain. [Pending](IntervalSums/Pending.lean) proves the bound for the actual pending set. [Family](IntervalSums/Family.lean) packs the lists for all distances and depths at once. The receiver reconstructs their indices from the turns. [GridHeader](IntervalSums/GridHeader.lean) recovers the grid from its exponent and a bit relative to the receiving interval. [GridTests](IntervalSums/GridTests.lean) reduces equality of the resulting readers to equality of two integer keys and gives the finite handoff test.

[Protocol](IntervalSums/Protocol.lean) checks a split using the parent and child tags. Each threshold either stops at the split or passes to a single child. The equality of claims is required only on the part of the list handed down. [Incoming](IntervalSums/Incoming.lean) localizes the search at a descendant. [Honest](IntervalSums/Honest.lean) proves that independently chosen canonical packings agree where needed. [ProtocolComplete](IntervalSums/ProtocolComplete.lean) proves that every permitted tree admits a labeling and all accepted labelings give its intended price.

[DecoratedCorrect](IntervalSums/DecoratedCorrect.lean) adds the tags to the ordinary grammar. A leaf is priced only on entry. [FlowSolveCorrect](IntervalSums/FlowSolveCorrect.lean) proves optimality and completeness of the solver for arbitrary acyclic systems, including systems with unequal child heights. The earlier [Bellman](IntervalSums/Bellman.lean) and [Program](IntervalSums/Program.lean) give a separate solver for layered tables.

### Size and independence

[ListCode](IntervalSums/ListCode.lean) and [ListBudget](IntervalSums/ListBudget.lean) count one family of lists. [PacketState](IntervalSums/PacketState.lean) includes all roles, slots, headers and recent turns. [CompactSize](IntervalSums/CompactSize.lean) adds ordinary state data and counts tuples. With $r$ additional rows the resulting bound is

$$
2^{C/\varepsilon}(n+|S|+|A|+|I|+r+20)^{4096},
$$

where $C$ is an absolute constant, $S$ denotes the automaton states, $A$ the alphabet and $I$ the queries. The estimate counts all root and tuple nonnegativity constraints and the $r$ inequalities. The number of visits is bounded by the same expression with $r=0$. The constants are deliberately loose. [Independence](IntervalSums/Independence.lean) gives a bijection of legal tuples preserving sources, children and letter emissions when the score functions, letter costs or signs change.

## Theorem 1 for long words

[Physical.all_lengths_approx](IntervalSums/PacketAll.lean) chooses the precision and moment for arbitrary lengths. [Physical.joint_columns_bound and Physical.joint_equations_bound](IntervalSums/PacketFormSize.lean) count all columns and equations when $\beta\le\sqrt{Q}$. [TheoremOne.small](IntervalSums/TheoremOne.lean) combines the bounds with the inclusions and chooses the numerical reduction. The bound is $2^{C Q\log_2(2+\beta)}N^C$ with a single absolute constant $C$. Here $N$ can be any common upper bound on the number of positions, queries, states, letters and addresses. The result uses the [JointLP](IntervalSums/JointLP.lean) matrix description with nonnegative auxiliary variables and free output coordinates.

For $\beta>\sqrt{Q}$ the proof uses the uniform size bound. Counting precise endpoint cells separately at every active location would cost too much.

### Short endpoint comparisons for the uniform bound

For a fixed height and a physical cover, group the anchor incidences by the cumulative mass of the absolute objective coefficients. [UniformBins](IntervalSums/UniformBins.lean) describes interval membership using the two bin numbers. [UniformBinSearch](IntervalSums/UniformBinSearch.lean) bounds the expected mass of incorrect answers by four times the cover mass divided by the bin count. This includes errors of the comparisons themselves. A common seed can be used, and the [joint observations](IntervalSums/UniformBinJoint.lean) are available before the coefficients are chosen. [UniformBinSize](IntervalSums/UniformBinSize.lean) bounds the number of records.

At a fixed height each cut lies in at most $60U_0$ covers by [UniformCoverBlocks](IntervalSums/UniformCoverBlocks.lean). [UniformCoverSites](IntervalSums/UniformCoverSites.lean) sums this bound over both incidences of every query. [EndpointMode](IntervalSums/EndpointMode.lean) shows that recoding the membership cells preserves the subdivision of the internal marks. [UniformCodec](IntervalSums/UniformCodec.lean) checks that the two recorded offsets implement exactly the bin test at full physical precision. For a normalized signed representation, [UniformCoverSeed](IntervalSums/UniformCoverSeed.lean) chooses a single seed with total membership error at most $480\cdot 2^{-m}\sum_i|\alpha_i|$ under the site and incidence inequalities.

At the full physical moment a raw position may be represented in a range much larger than the input. [UniformDirect](IntervalSums/UniformDirect.lean) replaces a raw record by a physical cut and leaf name. Every nonzero supplemental column has a preimage. [UniformDirectSize](IntervalSums/UniformDirectSize.lean) proves the uniform size bound for this smaller set of columns. [UniformCodecBudget](IntervalSums/UniformCodecBudget.lean) bounds the two costs simultaneously for the same seed. The membership error is at most $480\cdot 2^{-m}\sum_i|\alpha_i|$ and the total cost of the selected policies is at most $516\cdot 2^{-m}\sum_i|\alpha_i|$.

[UniformKey](IntervalSums/UniformKey.lean) shows that the comparison answers and short header determine the recoded packet. [UniformFamilyTest](IntervalSums/UniformFamilyTest.lean) derives nonnegative masses for layout records from the smaller table under agreement of the physical rows. [Program.adaptiveLP](IntervalSums/UniformRounds.lean) allows the sampler to choose the layout after seeing the signed representation and the objective. It requires both comparison estimates for those data.

[UniformFixed](IntervalSums/UniformFixed.lean) proves that a single family of rows suffices for all endpoint codes. The two boundary indices can change, while the routes and the physical rows at every seed stay fixed. [UniformFamilyBound](IntervalSums/UniformFamilyBound.lean) counts this table at the full physical moment. [UniformPaymentEstimate](IntervalSums/UniformPaymentEstimate.lean) bounds the two error terms simultaneously for a signed representation. [UniformScalarBound](IntervalSums/UniformScalarBound.lean) also covers a change in the selected pattern.

### Rounding from one fixed table

[UniformRecords](IntervalSums/UniformRecords.lean) combines the packet table, supplemental observations, cover inequalities and joint pattern tests. Each row is nonnegative on every truthful word. [UniformGate](IntervalSums/UniformGate.lean) recovers positivity of the records used by the chosen sampler from positivity on the fixed table.

[UniformTree](IntervalSums/UniformTree.lean) proves that the two membership tests select the same pattern as the scalar calculation, including when both tests admit the endpoint. The singleton has priority. [UniformPlan](IntervalSums/UniformPlan.lean) computes the truthful expectation. [UniformSignedObjective](IntervalSums/UniformSignedObjective.lean) supplies a seed for which the signed objective comparison costs at most $\varepsilon\lVert w\rVert_*/2$ and both site estimates hold.

The sampler uses this same seed. [UniformSiteBound](IntervalSums/UniformSiteBound.lean) transfers the two site estimates to the sampled tree. [UniformMarkBound](IntervalSums/UniformMarkBound.lean) charges at most four times the policy budget for internal comparisons. [UniformSamplePayment](IntervalSums/UniformSamplePayment.lean) and [UniformRankSample](IntervalSums/UniformRankSample.lean) together bound the error to the decoded word by

$$
\left(\frac{3\varepsilon}{8}+(5154+36)2^{-m}\right)\lVert w\rVert_*.
$$

[UniformSecond](IntervalSums/UniformSecond.lean) uses $2^m\varepsilon\ge 96192$ to fit this within the other half of the error allowance. [UniformAdaptive](IntervalSums/UniformAdaptive.lean) proves both inclusions for one matrix. [UniformCount](IntervalSums/UniformCount.lean) bounds the number of columns independently of the exponent and of all input magnitudes.

[TheoremOne.formulation](IntervalSums/TheoremOneFormulation.lean) combines the two branches. [CorollaryFormulation](IntervalSums/CorollaryFormulation.lean) instantiates the uniform estimate in the arbitrary-length and endpoint refinements. [JointLP.formulation](IntervalSums/JointLower.lean) uses the same matrix model for the lower bounds without adding inequalities.

## Computing with a grammar

A rational matrix can describe the span of a finite family of records without selecting a basis. For records $v_x$ let $G=\sum_x v_x v_x^\top$. [Gram.range_eq](IntervalSums/Gram.lean) proves that the range of $G$ is the span of the records. [GramJoint](IntervalSums/GramJoint.lean) gives rational LP equations using the positive and negative parts of the coefficients in this representation.

[TreeGram](IntervalSums/TreeGram.lean) computes an entry of $G$ for two rational weighted tree automata on the same acyclic grammar. Its arithmetic cost is polynomial in the state and tuple counts and the product of the two automaton sizes. [GramTree](IntervalSums/GramTree.lean) applies this construction when each coordinate is represented by such an automaton. The subsequent sections construct these automata from the rational input.

[EnumerateGap](IntervalSums/EnumerateGap.lean) generates the allowed truncated gaps without iterating over the full range of ranks. [EnumerateRows](IntervalSums/EnumerateRows.lean) generates monotone rows by extending shorter monotone rows. Both lists are complete and duplicate-free. Their bounds include rejected candidates.

[RationalReduction](IntervalSums/RationalReduction.lean) computes the transformed scale table from a list of rational query scales. Its height, scales, units and levels agree exactly with a single reduction used in the proofs above, even with repeated scales.

[EnumerateCompact](IntervalSums/EnumerateCompact.lean) bounds the visits to generate all sources and candidate tuples and inspect each candidate once. This includes the products for the three tag fields. [GramTurns](IntervalSums/GramTurns.lean) reads letters and recent turns at a given cut by rational tree automata.

[EnumerateRules](IntervalSums/EnumerateRules.lean) checks ordinary transitions. [EnumerateExtra](IntervalSums/EnumerateExtra.lean) reduces the annotation checks to the local predicates. Given their decision procedures and a rational evaluator for the local prices, [EnumerateSolution](IntervalSums/EnumerateSolution.lean) proves that the executable solver reports infeasibility or returns an accepted word within the error bound of Theorem 4. [GridEquality](IntervalSums/GridEquality.lean) proves that a finite grid name suffices to decide equality of the readers on the entire domain.

[GramCompile](IntervalSums/GramCompile.lean) adds the two-state tests for the shift inequalities. The construction assumes local automata for the other records and objective coordinates, positivity on the truthful mixture and a rounding guarantee on the larger family of all legal derivations. [TreeGramBits](IntervalSums/TreeGramBits.lean) bounds the intermediate rational sizes given a capacity bound for the grammar and bounds on the weights of the automata.

[RationalNames](IntervalSums/RationalNames.lean) and [RationalDemand](IntervalSums/RationalDemand.lean) compare the origins, widths and pending claims of two packets. [RationalJudge](IntervalSums/RationalJudge.lean) gives executable legality and root tests. The price field may be chosen independently since it is never inspected by these tests.

[EnumerateBound](IntervalSums/EnumerateBound.lean) counts visits for the rational solver including generation, merge sort, linear table lookups and recovery of the output. The count is at most $2^{O(1/\varepsilon)}N^{8192}$ in the formal size parameter. It counts a local predicate, a price, an equality test on states and a rational operation as primitives.

[GramProgram](IntervalSums/GramProgram.lean) constructs the full matrix from the supplied automata. [TreeGramSubtrees](IntervalSums/TreeGramSubtrees.lean) bounds the size of every valid subtree of the decorated grammar, including those rooted at unreachable states.

[RationalData](IntervalSums/RationalData.lean) specifies the input tables and the exact evaluator on the rational points of the unit square. [RationalPlan](IntervalSums/RationalPlan.lean) compiles these tables. [RationalPrice](IntervalSums/RationalPrice.lean) proves exactness of the entire local objective including both directional penalties. [Data.correct](IntervalSums/RationalDP.lean) proves the approximation guarantee and the visit bound for a single call to the resulting program. This includes both signs of the objective coefficients.

[EnumerateScaleBits](IntervalSums/EnumerateScaleBits.lean) bounds the bit sizes of transformed scales. [EnumeratePriceBits](IntervalSums/EnumeratePriceBits.lean) and [EnumerateFeeBits](IntervalSums/EnumerateFeeBits.lean) bound the rational arguments and prices given a bound on the output lengths of the score evaluator. [EnumeratePartial](IntervalSums/EnumeratePartial.lean) includes the rational offers discarded by the solver.

[RationalPreprocess](IntervalSums/RationalPreprocess.lean) counts deduplication, merge sorting and the passes over the scale table. [RationalVisitCost](IntervalSums/RationalVisitCost.lean) bounds the local annotation, price and state comparison work per visit. [RationalLocalRun](IntervalSums/RationalLocalRun.lean) shows that the metered procedures preserve the computed answer. [EnumerateBitBounds](IntervalSums/EnumerateBitBounds.lean) bounds the sizes of score arguments and the numbers stored in the scan by polynomials in the input length and the oracle output bound.

For the LP, [GramSite](IntervalSums/GramSite.lean) detects an incidence of an occupied block with an eight-state automaton. [GramSlack](IntervalSums/GramSlack.lean) computes the corresponding slack rows for a given static site table. [GramSlackFirst](IntervalSums/GramSlackFirst.lean) proves the first error estimate for signed rank samples with these inequalities.

[EnumerateTurnData](IntervalSums/EnumerateTurnData.lean) generates the states and tuples of the grammar with the turn memory. [GramSliceDescend](IntervalSums/GramSliceDescend.lean) checks several marked positions in a descendant block with one three-state automaton.

[GramLeafCounts](IntervalSums/GramLeafCounts.lean) characterizes a final cell by its path, the set of marks in that cell and the set of marks in its parent. [GramGate](IntervalSums/GramGate.lean) proves that exactly one such description passes the tests at each mark. [GramRawValue](IntervalSums/GramRawValue.lean) computes any rational function of the number of rounded marks to the left of the endpoint, using a telescoping sum. This avoids enumerating the possible positions of all the marks together. [GramRawCount](IntervalSums/GramRawCount.lean) gives the state count.

### Computing the score coordinates

[GramRationalCoordinate](IntervalSums/GramRationalCoordinate.lean) evaluates the physical coordinate function on rational data. [GramRationalCount](IntervalSums/GramRationalCount.lean) specializes the count automaton to the rational grid. [GramRationalPower](IntervalSums/GramRationalPower.lean) truncates the exponent in the subdivision test without changing its truth value. [GramRationalSize](IntervalSums/GramRationalSize.lean) proves that the common dyadic width is at most $10n$.

[GramNeighbor](IntervalSums/GramNeighbor.lean) checks adjacency from the recent turns and one common ancestor. [GramChoice](IntervalSums/GramChoice.lean) selects the local source whenever both certificates hold. [GramReaderValue](IntervalSums/GramReaderValue.lean) proves that the tag test accepts exactly the actual tag of the address. It combines those source choices with the three physical spans, turn suffix, rank bucket and two raw counts.

[GramOutput](IntervalSums/GramOutput.lean) constructs the rational score automaton by summing over the possible tags. [GramOutputValue](IntervalSums/GramOutputValue.lean) proves that it computes the raw payoff on every legal tree, including when neither endpoint contributes. This supplies the score coordinates for the grammar approach.

[GramRawReader](IntervalSums/GramRawReader.lean) reads a subdivision record at a specified block. [GramDirect](IntervalSums/GramDirect.lean) combines the tag test with two such records on the same input tree. [GramSiteReader](IntervalSums/GramSiteReader.lean) handles the physical site columns and [GramFeeReader](IntervalSums/GramFeeReader.lean) handles the fee columns. These statements use real coordinates in the specification of the local tests.

[GramOutputSize](IntervalSums/GramOutputSize.lean) bounds the number of states for the score automaton. [GramOutputBudget](IntervalSums/GramOutputBudget.lean) proves that both the score and the direct address tests use at most $B^{100}$ states when $B$ dominates $27$, $n$, $2^m$, $2^{2^m}$ and the size of the turn alphabet.

[GramCandidate](IntervalSums/GramCandidate.lean) reads a candidate site or its absence. Since the specification determines a unique candidate when one exists, the absence test subtracts the sum of the positive indicators from one.

[GramReaderSigns](IntervalSums/GramReaderSigns.lean) proves that the transition and final weights in the tag indicator belong to $\{-1,0,1\}$. [GramOutputWeights](IntervalSums/GramOutputWeights.lean) carries this property over to the direct columns. [GramDivisor](IntervalSums/GramDivisor.lean) bounds a common denominator for the scores using only the number of addresses and tags and the bit allowance for the evaluator. [GramFeeWeights](IntervalSums/GramFeeWeights.lean) gives the dyadic bound for both types of fee.

[GramRationalReader](IntervalSums/GramRationalReader.lean) compiles a subdivision test given rational coordinates, a header and a seed. [GramRationalDirect](IntervalSums/GramRationalDirect.lean) and [GramRationalSite](IntervalSums/GramRationalSite.lean) show that the rational readers for a supplied address or site column equal their specifications. [GramRationalSmall](IntervalSums/GramRationalSmall.lean) handles records addressed by physical indices.

For the compressed construction, [GramPairValue](IntervalSums/GramPairValue.lean) verifies the four candidate sites and nine rank buckets along with the ordinary address tag. [GramJointSites](IntervalSums/GramJointSites.lean) reads a simultaneous list of records on the trees where all indicated sites are realized. [GramOverlap](IntervalSums/GramOverlap.lean) computes the physical cover inequalities. [GramLayerSize](IntervalSums/GramLayerSize.lean) bounds the storage for the occupied slots and their headers.

[GramCompressed](IntervalSums/GramCompressed.lean) gates the four joint site measurements on their common enlarged tag. [GramRationalCompressed](IntervalSums/GramRationalCompressed.lean) constructs the test from the input table and proves equality with the specification. [GramOverlapSize](IntervalSums/GramOverlapSize.lean) accounts for the states and signs in an overlap row.

[GramEnumerateCodes](IntervalSums/GramEnumerateCodes.lean) enumerates the subdivision descriptions on a rational cell by decoding a finite set of bit strings and offsets. It bounds the number of proposals before discarding invalid or duplicate descriptions. [GramRationalProbe](IntervalSums/GramRationalProbe.lean) counts the visits of a transcript test and [GramRationalRawBits](IntervalSums/GramRationalRawBits.lean) bounds the sizes of its indices.

[GramInput](IntervalSums/GramInput.lean) derives the reduction and coordinates from a rational input, including both endpoints of every query. [GramParameters](IntervalSums/GramParameters.lean) computes the depth, moment and coordinate choice. [GramSwitch](IntervalSums/GramSwitch.lean) compares the square of the integral moment with $Q$. In the local branch this implies $\beta\le\sqrt{Q}$. In the other branch the factor $\log_2(2Q)$ is at most $3\log_2(2+\beta)$.

[GramEnumerateRows](IntervalSums/GramEnumerateRows.lean) enumerates records with the prescribed budget, including budget zero. [GramRationalFrame](IntervalSums/GramRationalFrame.lean) combines the transcript tests for the sources and slots. A missing transcript contributes the constant one.

[GramEnumerateCost](IntervalSums/GramEnumerateCost.lean) bounds the number of proposals for a physical row before filtering. [GramEnumerateDirect](IntervalSums/GramEnumerateDirect.lean) and [GramEnumerateCompressed](IntervalSums/GramEnumerateCompressed.lean) provide finite enumerations of the two kinds of address columns, given the rational table of coordinates.

[GramAllowance](IntervalSums/GramAllowance.lean) bounds all address and incidence tests by a common power of the enumeration budget. [GramLimits](IntervalSums/GramLimits.lean) combines the dyadic denominators of the shifts and fees with all the score denominators. [GramPrecision](IntervalSums/GramPrecision.lean) bounds the bit lengths in the Gram recurrence and the output matrix. Under bounds on the alphabets and test states, [GramProgramTime](IntervalSums/GramProgramTime.lean) gives an arithmetic operation count for the matrix calculation.

[GramEnumerateCoverage](IntervalSums/GramEnumerateCoverage.lean) and [GramEnumerateTop](IntervalSums/GramEnumerateTop.lean) compare the number of records with the number of proposals. For a zero budget the enumeration returns a single empty record immediately. [GramEnumerateFrame](IntervalSums/GramEnumerateFrame.lean) bounds the number of simultaneous choices of these records, including the optional entries. [GramResources](IntervalSums/GramResources.lean) verifies the alphabet and tuple bounds for the grammar after scale reduction.

[GramTurnInput](IntervalSums/GramTurnInput.lean) supplies the grammar states, legal tuples and root decisions from the rational reduction. [GramExtraReaders](IntervalSums/GramExtraReaders.lean) builds the supplemental tests for either choice of main table. [GramPriceSize](IntervalSums/GramPriceSize.lean) derives the score precision hypothesis from the input oracle.

[GramWork](IntervalSums/GramWork.lean) gives the cost of the Gram recurrence and dense output for supplied reader tables. The calculation charges a fixed polynomial of the input length and the bit allowance for an arithmetic operation. It includes unreduced products and differences. The hypotheses bound the number of readers, their states and their weights. Generating the readers themselves is a separate step.

[GramEnumerateExtraList](IntervalSums/GramEnumerateExtraList.lean) gives ordered, duplicate-free enumerations of all the supplemental columns, including the joint site records. [GramEnumerateFrameList](IntervalSums/GramEnumerateFrameList.lean) does the same for the simultaneous transcript choices. [GramEnumerateLayerCost](IntervalSums/GramEnumerateLayerCost.lean) and [GramEnumerateRawBudget](IntervalSums/GramEnumerateRawBudget.lean) count proposed entries before filtering.

[GramPrinted](IntervalSums/GramPrinted.lean) specifies a rational output table and its projected feasible region. [GramEmit](IntervalSums/GramEmit.lean) materializes this table from the two lists of tests. [GramModel](IntervalSums/GramModel.lean) uses the computed height in the specification of the real scale reduction. [GramClosedExtra](IntervalSums/GramClosedExtra.lean) and [GramInputExtra](IntervalSums/GramInputExtra.lean) obtain the supplemental alphabets and readers directly from the rational input.

[GramEnumerateMeasured](IntervalSums/GramEnumerateMeasured.lean) bounds visits and key comparisons for sorting and removing duplicates in the auxiliary lists and one frame. [GramEnumerateTarget](IntervalSums/GramEnumerateTarget.lean) converts this bound to the rate of Theorem 1 in both branches. [GramBatch](IntervalSums/GramBatch.lean) and [GramBatchUniform](IntervalSums/GramBatchUniform.lean) sum over all tuples, keys and comparison scripts, including the cost of a call that returns an empty list.

### The printed rational matrix

[Closed.printLP](IntervalSums/GramComplete.lean) takes rational tables, a positive rational accuracy and an exponent given by one, a rational number greater than one or infinity. The caller supplies enumerations of the finite input sets and decisions for the layered automaton. There is no objective argument. For $n\ge 2$ and $0<\varepsilon\le 1$, [Closed.printLP_formulation](IntervalSums/GramVerified.lean) gives both inclusions and the size bound for the actual output.

| Assertion about the output | Proof |
| --- | --- |
| The number of inequalities and the charge for computing the Gram matrix and writing the dense output satisfy the bounds in Theorem 1 under the stated input and primitive cost assumptions. | [GramBatchUniform](IntervalSums/GramBatchUniform.lean), [GramReadyWork](IntervalSums/GramReadyWork.lean), [GramDelivered](IntervalSums/GramDelivered.lean) |
| The projection onto the letter coordinates equals the projection of the joint hull. | [GramMarginalRegion](IntervalSums/GramMarginalRegion.lean), [GramMarginalClosed](IntervalSums/GramMarginalClosed.lean) |
| Every point of the joint hull has a feasible point with the same letter coordinates and score error at most $\varepsilon$. | [GramForward](IntervalSums/GramForward.lean), [GramForwardClosed](IntervalSums/GramForwardClosed.lean) |
| Every feasible point admits a point of the joint hull with the same letter coordinates and score error at most $\varepsilon$. | [GramGeoPackets](IntervalSums/GramGeoPackets.lean), [GramVerified](IntervalSums/GramVerified.lean) |

**How are the readers constructed?** The tuple fixes the cuts and the frame. [GramInputReadersPlan](IntervalSums/GramInputReadersPlan.lean) recovers the root cell from the common exponent and the displacement. Near the origin several displacements can name the same cell. [GramReadyHeader](IntervalSums/GramReadyHeader.lean) chooses a canonical displacement and proves that decoding gives the original cell. The [ordinary and compressed gates](IntervalSums/GramReadyClosed.lean) test individual positions on the derivation. A position needs at most 32 states. [GramInputReadersObserved](IntervalSums/GramInputReadersObserved.lean) proves that the columns suffice to test the installed records for every choice of search policies. In the compressed branch the objective and endpoint seed may be chosen after the LP is printed.

**Why are the letters exact?** Fix a tuple and omit every transcript. Each omitted slot contributes one. In the ordinary branch exactly one header passes when the tuple occurs. In the compressed branch fix any seed and ask no endpoint questions. Exactly one skeleton passes. Thus summing the corresponding rows recovers the tuple count. Even a signed combination that satisfies the LP must give nonnegative tuple totals. [GramMarginals](IntervalSums/GramMarginals.lean) samples the resulting flow and recovers the letters of a distribution over accepted words.

**How do we represent an accepted word?** Put the prescribed shift weights on the exact trees of an accepted word. This gives a feasible point with the score vector reported for that word in the earlier LP. Apply the outer inclusion for that LP. Since the letter vector is integral, every word of positive mass in a distribution with those letters is the original word. Hence the score error for that point is at most $\varepsilon$. Convexity gives the same conclusion for the whole joint hull.

**Why can the reverse inclusion be harder?** The word LP uses the exact shifted derivations. The Gram calculation includes every legal derivation, and its coefficient vector on these derivations can have negative entries. Recovering a distribution with the correct letters need not preserve its score.

For a nonnegative vector of mass one, use the empirical distribution on the given trees. [GramPositive](IntervalSums/GramPositive.lean) checks that the projected rank vector is the one decoded on each tree. The shift constraints therefore hold for this distribution. Averaging over the physical seed and applying the rank error bounds gives the second comparison in both branches. This argument also covers legal trees with inexact ranks.

**Which signed combinations need a sampler?** [Closed.printLP_of_packets](IntervalSums/GramProof.lean) proves both score inclusions under the hypothesis `PacketBound`. By [GramPacketCriterion](IntervalSums/GramPacketCriterion.lean), this hypothesis concerns only the branch selected by the printer and only combinations with a negative coefficient. In the compressed branch the seed must satisfy both signed cost bounds. The choice of the sampler may depend on the objective.

The sampler uses four facts about the enlarged grammar.

1. [GramOrdinaryExperiment](IntervalSums/GramOrdinaryExperiment.lean) constructs an enlarged grammar from local experiments and consistent edge laws. Its root seed is uniform for each individual input tree. [GramLegalPorts](IntervalSums/GramLegalPorts.lean) shows that the same seed reaches every occupied tuple. At a join, the two witnesses agree on all common observations. [GramLegalTransfer](IntervalSums/GramLegalTransfer.lean) reduces the transfer of an invariant to a comparison at one parent tuple.
2. [GramLegalMarksNames](IntervalSums/GramLegalMarksNames.lean) recovers the single-mark sums from verifier labels. [GramOrdinaryMarkTransfer](IntervalSums/GramOrdinaryMarkTransfer.lean) uses these sums to transfer the mark averages through the signed combination. This suffices for the search costs even when the seed and reconstructed ranks are correlated.
3. For compressed headers, [GramLegalTallySplit](IntervalSums/GramLegalTallySplit.lean) reduces recovery of the arm widths to consistency of the local keys at the split and its two extreme descendants. [GramLegalTallyPlan](IntervalSums/GramLegalTallyPlan.lean) then expresses the site fees as sums of tuple contributions.
4. [GramPacketRoles](IntervalSums/GramPacketRoles.lean) gives sufficient conditions on the local sampling and copying operations, the score on each input tree, and the budget along each edge. [GramLegalScore](IntervalSums/GramLegalScore.lean) uses the shift inequalities to bound the expected charge by $2592\,2^{-m}\sum_z |w_z|$. [GramPacketLocal](IntervalSums/GramPacketLocal.lean) combines the score bound with the mark and width conditions.

For the width check, [GramLegalKeys](IntervalSums/GramLegalKeys.lean) saves the full key on each sampled tuple. This leaves both the printed LP and the edge laws unchanged. [GramLegalArm](IntervalSums/GramLegalArm.lean) and [GramLegalArmJoin](IntervalSums/GramLegalArmJoin.lean) prove that a single parent–child join preserves the active slots, endpoint cells and scale pair up to the meeting block. [GramLegalParent](IntervalSums/GramLegalParent.lean) and [GramLegalArmOwner](IntervalSums/GramLegalArmOwner.lean) identify the unique owner of each cut at every height. [GramLegalArmBits](IntervalSums/GramLegalArmBits.lean) gives its turn and [GramLegalArmPath](IntervalSums/GramLegalArmPath.lean) carries the two endpoint observations up to the same tuple. At this tuple, [GramLegalMeeting](IntervalSums/GramLegalMeeting.lean) identifies presence with the split test and equates the two scale pairs.

Consequently [PacketExperiment.saved_widths](IntervalSums/GramLegalWidths.lean) discharges the width condition for every such experiment with $k\ge\mathrm{cap}(m)$ and positive precision. Its corollary `saved_tally` writes the total for **any** site fee as a sum of local contributions on every accepted tree with witnesses. This includes both charges used in the compressed branch.

**Where do the mark observations come from?** [GramLegalScan](IntervalSums/GramLegalScan.lean) keeps the verification transcript privately on the tuple. Along the path of a pending pivot, [GramLegalDownJoin](IntervalSums/GramLegalDownJoin.lean) and [GramLegalReportPath](IntervalSums/GramLegalReportPath.lean) show that the endpoint cells and the absolute leaf name are preserved. [GramLegalVerifierTerminal](IntervalSums/GramLegalVerifierTerminal.lean) gives a verifying tuple for each pivot. Its cut belongs to the reported cell in the projected tree, even when the local witness has different ranks elsewhere.

Different pivots can have different verifiers. [GramLegalReportCheck](IntervalSums/GramLegalReportCheck.lean) transfers all their confirmations to the source. The saved widths determine the physical header there. Replaying the subdivision with these confirmations identifies the [report for the projected block pair](IntervalSums/GramLegalReportSource.lean). [GramLegalObservations](IntervalSums/GramLegalObservations.lean) filters by the recorded distance and retention test and proves `HasVerifierNames` and `AdditiveMarks` for the same experiment, with $k\ge m+\mathrm{cap}(m)$ and positive precision.

**How do we compare the scores?** [LegalPackets.estimate](IntervalSums/GramGeoEstimate.lean) works directly with the packet experiment that retains the sampled lists. Fix an admissible signed combination $s$ with a negative coefficient, weights $w$, and, for the compressed branch, a cover seed satisfying both signed bounds. Write $f_z(R,t)$ for the value of address $z$ with ranks $R$ and physical seed $t$. The ordinary branch uses `rankValue` and the compressed branch uses `codedValue`. Let $R_\omega$ be the ranks of input tree $\omega$. The output tree $X$ of this experiment satisfies

$$
\left|
  \sum_\omega s_\omega\,\mathbb E_{t}\!
    \left[\sum_z w_z f_z(R_\omega,t)\right]
  -\mathbb E_X\!
    \left[\sum_z w_z f_z(R_X,t_X)\right]
\right|
\le \frac{2592}{2^m}\sum_z |w_z|.
$$

The first expectation uses a uniform seed on each input tree. The second uses the seed $t_X$ of the sampled tree. This seed can be correlated with $R_X$. The following argument avoids taking absolute values of the input coefficients.

1. Fix a legal input tree. [GramBuildExperiment](IntervalSums/GramBuildExperiment.lean) assigns a law to each occupied tuple and coordinates the two sides of each edge. Every reported packet has a witness in the input tree. By [GramGeoPacketTruthfulRank](IntervalSums/GramGeoPacketTruthfulRank.lean), projecting a truthful draw gives back this tree. [GramGeoInputScore](IntervalSums/GramGeoInputScore.lean) identifies the tuple marginals used by the printer with those of the assignment. The seed is uniform. Averaging the sum of local scores gives the inner expectation on the left, for [ordinary](IntervalSums/GramGeoPacketTrueScore.lean) and [compressed](IntervalSums/GramGeoUniformTruthful.lean) endpoints alike.
2. Take the signed combination of these exact identities. [Enlarged.score](IntervalSums/GramInterpretEdges.lean) identifies the result with the expectation of the same sum of tuple scores under a nonnegative law. The local witnesses on opposite sides of an edge can now come from different trees. [GramGeoJoinedVerification](IntervalSums/GramGeoJoinedVerification.lean) shows which records they must share.
3. On this law, [GramPayoffScoreBound](IntervalSums/GramPayoffScoreBound.lean) bounds the difference of the expected scores by the expected sum of the local budgets. [GramPayoffIncidenceTree](IntervalSums/GramPayoffIncidenceTree.lean) bounds that sum on each tree by the shift penalties. [GramPayoffEstimate](IntervalSums/GramPayoffEstimate.lean) uses the shift inequalities to obtain the factor $2592/2^m$. [GramGeoPacketRankValue](IntervalSums/GramGeoPacketRankValue.lean) and [GramGeoUniformTree](IntervalSums/GramGeoUniformTree.lean) identify the sampled value with the expression on the right.
4. The saved packet already contains the catalogue key and the seed used by the verifier. [GramBuildPayment](IntervalSums/GramBuildPayment.lean) recovers the mark and width bounds for this very law. [GramGeoPackets](IntervalSums/GramGeoPackets.lean) proves both packet criteria, and [Closed.packet_bound](IntervalSums/GramVerified.lean) instantiates the one selected by the printer.

**What does the time bound count?** [Closed.printLP_construction](IntervalSums/GramConstruction.lean) combines the approximation and size guarantee with [Closed.printLP_time](IntervalSums/GramReaderCostPrint.lean). The time calculation follows the branch that the printer selects. It uses the rational input and a polynomial primitive charge. In particular, $L$ bounds the original numerical input width, the bit lengths of the query masses and the finite exponent, and the size parameter $N$. The score oracle has output width at most $L^v$.

[GramReaderCostGrammar](IntervalSums/GramReaderCostGrammar.lean) counts grammar proposals, including rejected tuples. [GramReaderCostBatch](IntervalSums/GramReaderCostBatch.lean) charges candidate lists before duplicate removal. [GramReaderCostProbe](IntervalSums/GramReaderCostProbe.lean) counts prime selection and prefix evaluation. [GramReaderCostRecord](IntervalSums/GramReaderCostRecord.lean) and [GramReaderCostFrame](IntervalSums/GramReaderCostFrame.lean) bound the visits for the physical probes, monotone lists and slots in a frame. [GramReaderCostVisits](IntervalSums/GramReaderCostVisits.lean) assigns an allowance to each reader of the program, including supplemental and output readers. These are counts of the prescribed loops. The model assigns a charge to an entry evaluation according to this schedule.

[GramReaderCostTable](IntervalSums/GramReaderCostTable.lean) tabulates final, leaf, unary and binary transitions. A lookup can use a linear scan. Replacing the automata by these tables leaves the complete Gram output unchanged. [GramReaderCostProgram](IntervalSums/GramReaderCostProgram.lean) combines the setup and lookup costs with the matrix computation. [GramReaderCostBranches](IntervalSums/GramReaderCostBranches.lean) proves the resulting charge has the rate of Theorem 1 in both regimes. Write $P$ for the proposal allowance, $T$ for the cost of constructing the reader tables and $G$ for the number of Gram operations. Let $i$ be the number of queries. The total operation allowance is

$$
  s = \mathrm{startup}(i) +
       \bigl(P + T + G(1+4T)\bigr)\mathrm{perVisit}(i).
$$

Each scan costs at most $2T$. The formula reserves two scans even for a Gram operation that makes no lookup. With the combined width $B$ of the input and operands, the [primitive charge](IntervalSums/RationalBudget.lean) is $s(B+\lceil\log_2(s+1)\rceil)^r$. This bounds the prescribed schedule under the polynomial cost model. Justifying the charge of each primitive on a specific machine would require an implementation of those primitives.

### Running time of the example

[Data.arithmetic_time](IntervalSums/RationalTime.lean) gives a bound of $2^{O(1/\varepsilon)}N^{8250}$ for the operation allowance, including preprocessing, annotation checks, prices and comparison of entire states. Input table access and exact score evaluation are primitive operations in this count.

[Data.bit_time](IntervalSums/RationalBitTime.lean) uses a polynomial cost model for those operations. Let $L=N+b$ where $b$ bounds the input bit lengths. The score routine is required to return at most $L^r$ bits on rational inputs of the proved precisions in the unit square. This follows at the level of the model from the paper's polynomial evaluation hypothesis. [RationalBudget](IntervalSums/RationalBudget.lean) combines the bounds on operands and list indices. Charging a fixed power of their combined length per operation gives $2^{O(1/\varepsilon)} L^{O(1)}$ for fixed degrees. The proof covers all offers in the scan, including those ultimately discarded. The charge is a mathematical cost model. It does not measure compiled Lean or implement primitive rational arithmetic on a bit machine.

[Data.cached](IntervalSums/EnumerateCached.lean) passes a single prepared table to the lookups. The uncached solver can repeat the preparation when compiled. Lean proves equality of their answers. [Data.cached_bit_time](IntervalSums/EnumerateBitTime.lean) gives the correctness and cost bounds for the cached solver, including bounds for the unreduced products used in comparisons.

## Machine implementation

The [machine guide](Machine.md) separates tape transitions from the operation counts above. [Closed.printLP_tapes](IntervalSums/MachineStage.lean) connects both branches to one machine that turns the intermediate Gram table into the LP. [GramDot.print](IntervalSums/MachineRootLP.lean) starts one stage earlier with the operands for the root sums. [AllGram.formulation](IntervalSums/MachineFormulation.lean) starts at the expanded tensor transitions and runs the entire sequence of Gram updates. [Grammar.Work.tapes](IntervalSums/MachineGrammarWork.lean) uses the width certificate of the interval construction. [ReaderData.Universal.formulation](IntervalSums/MachineReaderLP.lean) starts at separate grammar and reader tables. [GramLP.readers](IntervalSums/MachineGramReaders.lean) constructs the readers from the original request. [GramLP.rawTapes](IntervalSums/MachineGramFull.lean) verifies the full construction of Theorem 1. [JointLP.rawTapes](IntervalSums/MachineJointLPFull.lean) uses it to print the common LP of Corollary 16.

[ScalarRaw.solveTapes](IntervalSums/MachineScalarSolve.lean) proves the complete tape bound for Theorem 4. [Catalog.tables](IntervalSums/MachineCatalogSource.lean) generates every candidate. [ScalarRaw.localChecks](IntervalSums/MachineOrdReady.lean) verifies the packet tests. [ScalarRaw.build_pt](IntervalSums/MachineScalarRules.lean) obtains the exact priced rule list for the [tree solver](IntervalSums/MachineTreeScalar.lean). The running time includes the supplied score routine on rational pairs in the unit square. The output agrees with the cached algorithm on every valid instance.

[GramLP.Endpoint.tapes](IntervalSums/MachineEndTapes.lean) proves the endpoint-sensitive construction time and size in Corollary 6. The input determines the scale table and the maximum number of distinct endpoints at any height. [Request.anchor_formulation](IntervalSums/MachineSparseRequest.lean) allows the coordinates used to build the LP to have different weights from the norm used to measure the error. The two inclusions for the original weights follow from [exactness at every tested anchor](IntervalSums/MachineAnchorExact.lean).
