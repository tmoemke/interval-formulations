# The bit machine for interval sums

[GramLP.rawTapes](IntervalSums/MachineGramFull.lean) starts with the
original rational instance of Theorem 1. Its input has $b$ bits.
For a fixed polynomial-time score evaluator the theorem supplies a single
finite control and a constant $k$ for every input in the family. Set
$Q=1/\varepsilon$ and $\beta=\min\{p,\log_2(1+n/Q)\}$. The control
halts with the complete coefficient table in at most

$$
T = (b+2)^{5k}\,2^{kQ\log_2(2+\min\{\beta,Q\})}
$$

transitions. Every prefix of the computation uses at most $b+4T+4$
tape cells. The cost includes generating the grammar, evaluating the
scores and writing the matrix. The number of inequalities satisfies
the separate structural bound of Theorem 1. The proof of the two
inclusions applies to the very matrix that the machine prints.

[GramLP.Carries](IntervalSums/MachineGramBudgetEncode.lean) specifies the
output. Position and letter determine the first visible coordinates.
The score addresses follow in input order. The auxiliary variables have
a common enumeration for the rows and columns. Reading the coefficient
at any two indices in that order gives its exact rational value.

Theorem numbers follow the companion manuscript. The [proof guide](Proofs.md) connects these machine statements to the underlying formulation and optimization results.

## Starting with a grammar

[ReaderData.tapes](IntervalSums/MachineReaderLP.lean) gives one
deterministic four-tape machine for all finite grammars and rational
coordinate automata. The input lists the states, productions and each
reader's own rational table. It contains no product states, tensor
coefficients, numerical addresses, initial Gram entries or schedules.
[ReaderData.Universal.formulation](IntervalSums/MachineReaderLP.lean)
bounds the input and running time and gives the projection theorem for
the coefficients written by that machine.

* [ReaderEncode](IntervalSums/MachineReaderEncode.lean) assigns a name
  to each state of a reader and records the transition values for
  zero, one and two children. [ReaderSize](IntervalSums/MachineReaderSize.lean)
  bounds the bit length by a polynomial in the table dimensions and
  coefficient widths.
* [ReaderPlan](IntervalSums/MachineReaderPlan.lean) constructs the
  product states and reads the two coefficients for each term.
  [ReaderAgreement](IntervalSums/MachineReaderAgreement.lean) proves
  equality with the required named plan, including the transposed order
  at the root.
* [Grammar.Work.readerTapes](IntervalSums/MachineReaderWork.lean)
  applies the same machine to the interval printer, using the
  intermediate width from its operation bound.

The following sections describe the later stages of this same run.
[AllGram.formulation](IntervalSums/MachineFormulation.lean) is the
entry point when the expanded instructions are already available.

### What the input contains

For each pair of coordinates, a table position names a grammar state
and a pair of automaton states. The [input](IntervalSums/MachineAllGram.lean)
lists the final root instructions, an initial table of zeros and one copy
of the transition instructions per round. Each update lists a rational
tensor coefficient and up to two table positions for each contributing
production. The controller reads the old values at those positions,
including repeated reads of the same field. No intermediate value or
Gram entry is supplied.

* [Load.run](IntervalSums/MachineLoad.lean) separates two streams.
  [Gather.run](IntervalSums/MachineGather.lean) replaces a reference
  by the indicated canonical field, restoring the table after each read.
* [Round.run](IntervalSums/MachineRound.lean) evaluates the resulting
  lists of triple products. [Tensor.update_eq](IntervalSums/MachineTensor.lean)
  proves that each result is the corresponding next table entry.
* [Keep.run](IntervalSums/MachineKeep.lean) protects pending instructions
  while a subroutine uses all four stacks. [Iterate.run](IntervalSums/MachineIterate.lean)
  performs every round. [Schedule.run](IntervalSums/MachineSchedule.lean)
  composes these steps with the root sums and output procedure.

### What the bounds depend on

Write $s$ for the number of grammar states, $t$ for the number of
production labels, $m$ for the number of coordinates and $k$ for the
largest number of states of any coordinate automaton. With $a$ table
entries and intermediate width $w=8r(N+1)$, Lean proves

$$
a \le m^2sk^2, \qquad \text{table length} \le a(4w+7).
$$

[MachineGramBound](IntervalSums/MachineGramBound.lean) bounds the lengths
of both instruction lists. [AllGram.inputBound and AllGram.timeBound](IntervalSums/MachineFormulation.lean)
give explicit polynomials in $s,t,m,a,k,w$. Every prefix of a run of
at most $T$ transitions occupies at most the initial input length plus
$4T+4$ represented cells. The number of accepted trees occurs only in
the specification.

Producing the original grammar and reader tables from the interval
instance is a separate step. A supplied score routine needs its own
polynomial evaluation guarantee.

## Reading a matrix entry

What does a single lookup cost when the control can see only one symbol
per tape? Suppose the two indices and the matrix occupy $s$ bits on a
single input tape. The same four-tape machine returns any in-range entry,
erases the input and clears both scratch tapes in at most $14s$ transitions.
At every step, the four tapes together have at most $57s+4$ represented
cells, including blank cells between stored symbols and the scanned positions.

[Lookup.matrix_query](IntervalSums/MachineMatrix.lean) proves this claim for
any rational matrix with specified row and column orders.
[Query.Computes](IntervalSums/MachineQuery.lean) specifies the initial and
final configurations, time bound and space bound. The three applications use
the same control.

* [Lookup.gram_query](IntervalSums/MachineMatrix.lean) returns the exact inner
  product of the selected automata, summed over all accepted trees, from a
  materialized Gram matrix. The number of trees is absent from the time bound.
* [Cache.cached](IntervalSums/MachineCache.lean) reads the cap, height or an
  ordered scale from the table produced by `Counted.start`. It bounds the
  request length in terms of the input width and original number of scales.
* [IntervalSums.TurnRead.Physical.Build.Closed.printLP_capped](IntervalSums/MachinePrinted.lean)
  applies the lookup theorem to the rational LP printed by the construction.
  The coefficient width used in the operation bound also bounds the length
  of the matrix encoding. Capping $\beta$ at $Q$ preserves the matrix and
  costs at most a factor of five in the polynomial degree.

## The cost of an instruction

[Fields.Control](IntervalSums/MachineFields.lean) has a finite list of states
and a proof that every state occurs. A transition sees the state and the four
top symbols. On each stack it may push one bit, pop or do nothing. No transition
sees an entire stack, its length or the number represented by its contents.

[Multitape.compile](IntervalSums/MachineTapes.lean) realizes these transitions
on four two-way infinite tapes. The alphabet consists of zero, one and a blank.
For a push, the head first moves left and then writes the new bit. For a pop,
it erases the scanned bit and moves right. The other heads can act simultaneously.
[Multitape.simulate](IntervalSums/MachineTapes.lean) proves that a halting run
of $t$ stack instructions takes exactly $2t$ tape transitions and preserves
the entire specified output configuration. The list of control states is generated on demand. Its length grows by
a factor of $82$, including $3^4$ possible pending writes per state.

[TM.run_space](IntervalSums/MachineTapes.lean) charges at most four additional
represented cells per step. Every run prefix satisfies the bound. A head can
also cross at most one new cell on its tape in a step.

[Frame.simulate_tapes](IntervalSums/MachineFrame.lean) lets an arbitrary
subroutine run above saved data on each of the four stacks. A one and a
payload bit encode an active bit. A zero in the marker position ends the
active stack. In this representation $t$ stack instructions take exactly
$8t+4$ tape transitions, independently of the four saved suffixes. The
theorem starts and ends with framed stacks.

## The encoding and the scan

[MachineCodec](IntervalSums/MachineCodec.lean) encodes a natural number with a
unary width followed by its binary digits, least significant digit first. Zero
uses one binary digit. A rational has a sign bit followed by the absolute
numerator and positive denominator in lowest terms. A list has a unary length
followed by its fields. A matrix is a list of rows.

The prefix laws permit successive reads with an arbitrary suffix.
`Codec.decode?_eq_some_iff` characterizes canonical complete inputs. The
machine theorems assume valid fields and in-range indices. They give no
recognizer for malformed requests.

| Operation | Stack steps | Proof |
| --- | ---: | --- |
| Copy a natural field of length $s$ | $2s+2$ | [Fields.copy_field](IntervalSums/MachineFields.lean) |
| Remove its header and retain $d$ digits | $3d+3$ | [Fields.unpack_field](IntervalSums/MachineFields.lean) |
| Copy a rational field of length $s$ | $2s+3$ | [Fields.copy_rat](IntervalSums/MachineFields.lean) |
| Skip a rational field of length $s$ | $s+3$ | [Fields.skip_rat](IntervalSums/MachineFields.lean) |
| Retrieve one field from $s$ matrix bits with the indices already on the destination | $\le 6s$ | [Lookup.lookup](IntervalSums/MachineLookup.lean) |
| Read both indices, retrieve the field and clear the remaining input of a request with $s$ bits | $\le 7s$ | [Query.run](IntervalSums/MachineQuery.lean) |

The version with separate inputs preserves the unused suffixes. It is suitable
for use inside another scan. If the dimension is $k$ and each entry satisfies
`TreeGram.Fits w`, [length_gramTape](IntervalSums/MachineBits.lean) bounds the
matrix length by $k(k(4w+8)+2)+1$. Under the grammar and automaton hypotheses,
[Lookup.gram_data](IntervalSums/MachineMatrix.lean) obtains $w=8r(N+1)$ from
the existing bit bound for a single entry.

## Arithmetic and the scope of the result

[Binary.add](IntervalSums/MachineAdd.lean) and
[Binary.multiply](IntervalSums/MachineMul.lean) operate on unsigned binary
words. [Binary.subtract](IntervalSums/MachineSubtract.lean) uses the final
borrow to decide strict order or return the truncated difference.
[Binary.pack](IntervalSums/MachinePack.lean) removes redundant high zeros
and writes a canonical field. [MachineArithmetic](IntervalSums/MachineArithmetic.lean)
combines input parsing, arithmetic and output formatting. For $s$ bits in the
two input fields, [Arithmetic.computes](IntervalSums/MachineArithmetic.lean)
gives tape bounds of $10s+18$ for addition, truncated subtraction and strict
comparison and $3s^2+9s+14$ for multiplication.

[Apply.tapes](IntervalSums/MachineApply.lean) also accepts two adjacent
fields embedded in a longer stream. It preserves the remaining input and
the prior destination, including the cost of adding and removing the frame.
[Swap.run](IntervalSums/MachineSwap.lean) exchanges adjacent fields.

[Product.computes](IntervalSums/MachineProduct.lean) multiplies two signed
rational inputs of total length $s$. It forms the denominator product first,
then the numerator product and the sign. Its bound is
$14(3s^2+9s+14)+22s+90$ tape transitions. For instance, multiplying
$2/3$ by $-3/5$ writes the fields for $-6/15$.
[Product.read_result](IntervalSums/MachineProduct.lean) proves that the
reader returns the exact product, here $-2/5$.
The raw product may have common factors or a sign bit on zero. The same
is true of a raw sum. The two forms are useful when the next operation
can work directly on unreduced data. For chained computations the
canonical machines return a reduced field with a positive denominator
and a unique representation of zero.

The following bounds count tape transitions for $s$ input bits. For
binary operations $s$ is the combined length of the two operands.

| Operation | Upper bound | Proof |
| --- | ---: | --- |
| Unsigned quotient and remainder | $3s^2+10s+16$ | [Division.computes](IntervalSums/MachineDiv.lean) |
| Greatest common divisor | $42s^3+178s^2+316s$ | [Gcd.computes](IntervalSums/MachineGcd.lean) |
| Fraction reduction | $84s^3+440s^2+1028s+720$ | [Reduce.computes](IntervalSums/MachineReduce.lean) |
| Signed comparison | $42s^2+316s+950$ | [Compare.computes](IntervalSums/MachineCompare.lean) |
| Signed sum before reduction | $210s^2+802s+1360$ | [RationalSum.computes](IntervalSums/MachineSum.lean) |
| Canonical sum | $2016s^3+5490s^2+6970s+3530$ | [Canonical.computes](IntervalSums/MachineCanonical.lean) |
| Canonical product | $2016s^3+5364s^2+6464s+2742$ | [Canonical.time_eq](IntervalSums/MachineCanonical.lean) |

[Canonical.fractions](IntervalSums/MachineCanonical.lean) also accepts
unreduced inputs with positive denominators and preserves both stream
suffixes. [Compare.products](IntervalSums/MachineCompare.lean) compares
two raw products. Two Euclidean steps suffice to lose one bit in the
gcd computation. This gives a cubic bound with quadratic division.

## From the Gram recurrence to the LP

[Dot.computes](IntervalSums/MachineDot.lean) evaluates a list of interleaved
rational pairs. The result is a single canonical field, including for the
empty sum. The tape-time bound is quartic in the encoded input length.
The [width proof](IntervalSums/MachineDotWidth.lean) charges growth of the
accumulator to the bits already consumed. It requires no promise on the
size of partial sums.

* [GramDot.cell_from_factors](IntervalSums/MachineGramCell.lean) computes
  a cell of the next tensor table. A binary production supplies three
  fields, the coefficient and the two child values. A missing child has
  value one. The control performs both multiplications and the addition.
* [GramDot.entry_tapes](IntervalSums/MachineDotGram.lean) sums the weighted
  entries of the last table over root and product states. Lean identifies
  the result with the inner product over accepted trees.
* [GramDot.print](IntervalSums/MachineRootLP.lean) performs all these
  final sums in one run and prints the equations. Its input consists of
  a dimension and one list of pairs per Gram entry. If there are $m$
  coordinates, at most $k$ states per automaton, $a$ grammar states and
  width $w=8r(N+1)$, the input has at most
  $m+1+m^2(ak^2(8w+15)+1)$ bits. No accepted trees are enumerated.
  The total time is at most [Batch.time](IntervalSums/MachineBatch.lean)
  plus $128s+6$, where both terms use the total input length $s$.

For an already materialized Gram matrix the time is linear.
[Closed.printLP_tapes](IntervalSums/MachineStage.lean) covers both
branches of the interval printer. It proves equality with the old
printer and retains the capped size and operation bounds. For every
complete, duplicate-free order of the fields it also proves the following.

* From a matrix of $s$ bits the machine writes the LP in at most $20s+2$
  tape transitions. The output has at most $3s$ bits. Every run prefix
  occupies at most $81s+12$ represented cells.
* Both blocks are in row-major order. The first is the identity. The
  second contains $G_{ji},-G_{ji}$ for each $j$ in row $i$. The positive
  coefficient belongs to the negative part of the multiplier because
  the sum is subtracted in the equation.
* [Blocks.decode](IntervalSums/MachineCoefficients.lean) recovers every
  coefficient. The only omitted rows are equations of the form $0=0$.
  [Blocks.gram](IntervalSums/MachineGram.lean) gives the projection theorem
  directly for the decoded equations.

[Multitape.runUntil_iff](IntervalSums/MachineDotEval.lean) verifies a
tail-recursive evaluator that computes the actual tape transitions
without allocating the list of all possible control states. For a small
example, run the following in a Lean file after building the project.

```lean
import IntervalSums.MachineRootLP
open IntervalSums.Machine
#eval Dot.evaluate [(2/3,-3/5),(-1/2,-4/5)]  -- some 0
#eval RootSums.execute (RootSums.input 1 [[(1/2,1/3)]])
```

## Composing tape computations

[PT.tapes](IntervalSums/MachinePoly.lean) gives one finite control and one
exponent for a whole family of inputs. If the resource parameter is $R$,
the time is at most $(R+2)^k$. Only the argument bits are supplied.
Neither $R$ nor the index of the input is written onto a tape. The space
bound applies to every prefix. The following operations preserve this
guarantee.

* [Products and branches](IntervalSums/MachinePairPT.lean) pay for making
  copies and protecting the inactive argument. Branches may use the
  condition in their correctness proofs.
* [Iteration](IntervalSums/MachineLoopPT.lean) reads a unary count. The
  same body program is used for every reachable state, including the
  first and last calls. The step guarantee bounds all intermediate lengths.
* [Folding](IntervalSums/MachineFoldPT.lean) reads a stream of framed
  records. [Table generation](IntervalSums/MachineMapPT.lean) concatenates
  variable-length results and lets every call consult the original data.
  [Tabulation](IntervalSums/MachineTabulatePT.lean) also produces framed
  tables and repeated schedules.

[Words.tapes](IntervalSums/MachineWords.lean) enumerates the words of
length $b$ from its unary encoding in exactly
$2(2^b(3b+7)+b-2)$ tape transitions.
[Words.candidates_pt](IntervalSums/MachineWordsPT.lean) generates and decodes
the full candidate list given its format parameters in unary. The bound
is polynomial in those parameters and the number of candidates. Short
or incomplete bit patterns are decoded according to the total reader
used by the counter construction.

## Named entries and signed paths

[Named.tapes](IntervalSums/MachineNamedGram.lean) starts one step earlier
than the expanded instruction format. Each term supplies **two separate
reader coefficients** and up to two symbolic names for child entries.
The names may be any injective binary encoding. The machine multiplies
the two coefficients, searches the name table, emits numerical addresses,
creates the initial zeros, and replicates the round schedule. Lean proves
bit-for-bit agreement with the input of the existing Gram computation.
One control and exponent work for all grammars and readers. If $b$ is
the length of this named input and $w$ bounds the intermediate widths,
the time is at most $2(b+w+2)^d$. Only the named input is on tape.
The reader machine above constructs these lists on tape.

[PT.lookup](IntervalSums/MachineLookupPT.lean) reads variable-length
payloads from records with distinct keys. [PT.address](IntervalSums/MachineAddressPT.lean)
finds the first occurrence of a key by a scan. Both operations charge
for all comparisons. [PT.sumMapRat](IntervalSums/MachineRatPTSum.lean)
computes a sum over a table. Its proof bounds the width of every partial
sum from the encoded summands. The rational and natural field operations
also cover division, rounding and conversion between binary fields and
unary loop counts.

[Path.Solve.tapes](IntervalSums/MachinePathSolve.lean) solves a signed
longest-path problem given the expanded instructions for a nonempty
sequence of layers. It keeps an absence flag distinct from every score,
including negative scores. For $m$ edge labels it stores the path in
base $m+1$ and recovers the edge indices by repeated division. It outputs
a zero for infeasibility or a one followed by the indices in forward
order. The input bound, step bound and space bound include the cost of
recovering the path. The counter machines below generate the expanded instructions from
the original graph and query data.

## From counter inputs to tables

[Words.Lists.Input.tapes](IntervalSums/MachineWordsLists.lean) is the
tape version of Theorem 7. The input specifies the number of cuts,
the largest level, the cap bound, rational accuracy and the list of
queries, including prices, endpoints, levels and the relevant caps.
One machine gives both the list guarantee and the complete printed
lists. For input bit length $b$ and index length $B$, it takes at most
$(b+n+h+K+2^B+2)^d$ tape steps. The output encoding uniquely determines
all the counts. Empty query lists are allowed.

[Words.Lists.Input.tapes_width](IntervalSums/MachineWordsWidth.lean)
includes the numerical bound for $0<\rho\le 1$ and $m\ge 1$,

$$
B\le 18K\bigl(\log_2(2m)+(h+1)\log_2(2K/\rho)\bigr).
$$

This is the length of the index of an entry. The machine writes the
expanded vectors and pays for all those bits.

[Dyadic.Source.tapes](IntervalSums/MachineDyadicSource.lean) covers the
signed choice of parameters for Theorem 11. The machine groups absolute
coefficients by query, computes levels from rational scales, and builds
the lists for all coordinates at all cuts, starting from the slot map
and rational query data. Its time bound is $N^{O(dQ\log(2dQ))}$ with
the size parameter defined in the source.

[Path.Compile.tapes](IntervalSums/MachinePathTime.lean) starts at the
other end of the signed algorithm. It takes the ordered edge table with
endpoint names and the availability bits and signed rewards for each
layer. One polynomial in this input length bounds the construction of
the adjacency lists, the relaxation steps and the printing of a best
path or an infeasibility flag.

## Signed optimization for several counters

[Words.Signed.tapes](IntervalSums/MachineWordsSolve.lean) starts with
the [ordinary input](IntervalSums/MachineWordsSigned.lean), including
the slot map, named graph, increment and availability tables, query
data, original objective and score descriptions. No list, expanded
edge, evaluated reward or solution is part of this input. The machine
computes all lists, enumerates the expanded edges, checks legality,
clips the score arguments, charges every failed test and optimizes
the resulting signed objective. It writes either an infeasibility
flag or a sequence of **original** edge names with the additive
guarantee of Theorem 11.

For a tape of length $b$, $u=g(n)$ slots, $m$ queries, $d$ coordinates
and $Q=1/\varepsilon$, the time is at most

$$
(b+1)^k (u+m+d+2)^{6673 k dQ\log_2(2dQ)}.
$$

One program and exponent work for the whole family. The only supplied
computation is the [score evaluator](IntervalSums/MachineDyadicScore.lean).
Its hypothesis requires one polynomial-time tape algorithm from a
description and the rational argument vector to the exact rational
score. The cost of evaluating it is included. Every run prefix satisfies
the space bound. The mathematical hypotheses on the graph, score and
query representation are in [Signed](IntervalSums/MachineWordsSigned.lean).

[Words.Signed.rawTapes](IntervalSums/MachineDyadicSolve.lean) removes
the slot map from the input. The first pass finds the largest allowed
increment at each position and forms the prefix sums. The same bound
holds with $u+m+d+2$ replaced by $n+m+d+2$ plus the sum of those maxima.
This quantity is at most `CutSize.inputSize + 2`. The theorem
`rawCombined` gives the corresponding bound in terms of the combined
input size.

## The formulation for several counts

[VectorLP.tapes](IntervalSums/MachineVectorTapes.lean) prints the sparse
network formulation of Theorem 11 from the original increments, query
data, positive normalized rational masses and score descriptions.
[VectorLP.rationalTapes](IntervalSums/MachineVectorBudgetRational.lean)
reads the rational exponent and computes the required ceiling in binary. Zero selects
the maximum norm. The machine chooses the construction on tape and
computes all nonzero data. The projection retains both the original
arc marginals and the scores. [Sparse.projection_unique](IntervalSums/MachineVectorUnique.lean)
shows that the output determines the projection for fixed names and
orders. [VectorLP.namedTapes](IntervalSums/MachineVectorNamedTapes.lean)
specifies these names in the conclusion. Each expanded edge name contains
the original arc name and the two counter states. The score rows follow
the input order.

Write $L$ for the input length plus the structural charge in `solverSize`.
The time bound is $L^{O(dQ F)}$ with
$F=\min\{\lceil p\rceil\log_2(2Q)+\log_2(2d),\log_2 L\}$ for finite
$p$, and $F=\log_2 L$ for the maximum norm. The separate row bound
uses the structural input size and is independent of coefficient widths.
The same hypothesis on the score evaluator applies as for signed paths.

## One sum

[ScalarRaw.solveTapes](IntervalSums/MachineScalarSolve.lean) is the
four-tape proof of Theorem 4. For a request of $b$ bits, the running
time is at most

$$
(b+2)^k 2^{2^{20} k/\varepsilon}.
$$

One program and exponent work for all requests in the family. The
machine reads the graph, contributions, scales, address rows, score
descriptions, signed coefficients and accuracy. It returns an
infeasibility flag or an accepted word whose payoff is within
$\varepsilon\sum_z |w_z|$ of the optimum. The score hypothesis
requires a polynomial-time machine evaluating the descriptions on
rational pairs in the unit square. Its cost is included. The proof
bounds the space occupied at every prefix by $b+4T+4$, where $T$
is the stated time bound.

[Request.cached](IntervalSums/MachineScalarSolve.lean) identifies
the returned tape with the encoding of the result of the cached Lean
solver. [ScalarRaw.build_pt](IntervalSums/MachineScalarRules.lean)
constructs the exact input of the tree algorithm from the original
request. The component proofs below are independently reusable.

[ScalePT.tapes](IntervalSums/MachineScaleTime.lean) constructs the
ordered scale table, chooses the precision and depth and converts the
scales and contributions. The arithmetic is binary. The running time
is polynomial in the encoded request length.

[TreeDP.scalar_tapes](IntervalSums/MachineTreeScalar.lean) takes the
states and priced productions in enumeration order, sorts them by height,
performs all lookups and signed comparisons, and returns the same
word as `Enumerate.execute` or the infeasibility flag. The time bound
is polynomial in the length of this intermediate input. The proof
charges for copying witnesses and placing all letters in order.

[Catalog.tables](IntervalSums/MachineCatalogSource.lean) enumerates
all states and rule candidates. The gap generator iterates over exponents
and mantissas and stores the gap values in binary. Ordered rows are
generated by extending shorter rows. Padding by zero bounds every
intermediate table by the final count. For a dependent product the
machine forms the suffix tables, again bounded by the final count.
The argument includes the time spent on rejected extensions.

[ScalarRaw.ordRule](IntervalSums/MachineOrdRaw.lean) tests ordinary
legality from the original instance and a candidate, and
[PT.priceTag](IntervalSums/MachineScaleDecode.lean) computes the charge
of a compact tag. The latter uses a polynomial-time score evaluator
on a pair of rational arguments in the unit square.

## Common words

[Common.uniform](IntervalSums/MachineCommonTime.lean) proves the
construction time for Theorem 15. For every fixed bound on the number
of parts of a rule, a single control takes a graph and grammar to
the complete product grammar in polynomial time. It preserves the
order of emitted arcs and child occurrences. The output lists all
states with root flags and all rules with their original names.
[Common.Data.nodup](IntervalSums/MachineCommonProof.lean) verifies
that distinct states and rules receive distinct names.

[Joint.tapes](IntervalSums/MachineJointSolve.lean) gives the signed
optimization part of Corollary 16. The machine reads the original
instance, generates the counter graph, and supplies its expanded arcs
as the alphabet of the scalar problem. It projects the answer to
original arc names. Parallel arcs remain distinct. If the two accuracy
parameters are $\varepsilon$ for the counters and $\eta$ for the scalar
queries, the loss is at most $\varepsilon\sum_d|w_d|+\eta\sum_z|v_z|$.
The time bound for the signed counter algorithm acquires an additional
factor $2^{O(1/\eta)}$. Both score routines are charged.

## Generating the scalar formulation

[GramLP.Request](IntervalSums/MachineGramRequest.lean) contains the
rational exponent or a zero for the maximum norm, query masses and
endpoints, graph, scales, contributions and score descriptions.
[GramLP.useLocal and GramLP.useMass](IntervalSums/MachineGramParams.lean)
choose the construction using rational comparisons. The
[coordinate scan](IntervalSums/MachineGramCoords.lean) includes both
endpoints of every query, with multiplicity.
[LPPT.tuples_pt](IntervalSums/MachineLPTuples.lean) filters the grammar
candidates using the turn tests. [Single.readers_pt](IntervalSums/MachineSingleFamily.lean)
prints the reader tables given machines that enumerate the states and
evaluate their local transitions.

[GramLP.grammar](IntervalSums/MachineLPGrammar.lean) generates the scalar
grammar from the instance and its matching reduction.
[GramLP.compile_pt](IntervalSums/MachineLPCompile.lean) takes generators
for the auxiliary and reporting readers, derives the required widths
and prints the matrix. [GramLP.verified](IntervalSums/MachineGramBudgetPrint.lean)
specializes the formulation and operation bounds to the encoded instance.

The [header and skeleton generators](IntervalSums/MachineGramHeaders.lean)
enumerate the two kinds of endpoint information. Given a comparison
script, [Probes.check_pt](IntervalSums/MachineGramCheck.lean) runs the
walk and verifies every reply using exact rational arithmetic.

[GramLP.headers_pt, skeletons_pt and scripts_pt](IntervalSums/MachineGramEndpointTables.lean)
generate the endpoint data directly from the input. The comparison
machine removes duplicate requests before it builds the table of scripts.
[GramLP.genPhysical](IntervalSums/MachineGramSources.lean) enumerates a
common seed for every occurrence at each distance, given a bound on
the number of possible seeds.

[GramLP.matrixTapes](IntervalSums/MachineGramBudgetTapes.lean) combines
the matrix guarantee with the tape and space bounds under the
[Readers hypothesis](IntervalSums/MachineGramBudgetJoin.lean).
The hypothesis asks for uniform machines to generate the auxiliary
columns and score readers in each of the two branches.

[GramLP.reportedLocal and reportedCoded](IntervalSums/MachineYieldOutput.lean)
discharge the score-reader part of that hypothesis from the original
instance and the score evaluator. [Gate.slot_pt](IntervalSums/MachineLPSlot.lean)
recovers the geometry of a physical location.
[Forest.generate](IntervalSums/MachineForestTables.lean) lists pruned trees
by increasing size. [Forest.valid](IntervalSums/MachineForestCheck.lean)
tests the admissibility of the two trees of a descriptor.

[Physical.descriptors_pt](IntervalSums/MachinePhysicalNames.lean) enumerates
the legal pairs of trees and the retained marks. For each pair the
[cursor](IntervalSums/MachineCursorMachine.lean) recovers the pivot ranks
and the ancestor tests. [Physical.rows_pt](IntervalSums/MachinePhysicalRows.lean)
adds the answers. There is a single list of replies for all the pivots.
A nondecreasing sequence of cuts divides this list among the retained
pivots. Each pivot receives its block followed by blank entries.
[Walk.onto](IntervalSums/MachineWalkFill.lean) proves that this gives
every admissible record, including the empty record.
[Walk.values_pt](IntervalSums/MachineWalkOutput.lean) implements the
enumeration within the [joint budget](IntervalSums/MachinePhysicalRoom.lean).
The advantage is that the machine pays for the reply list only once.

[Single.Ready.reader](IntervalSums/MachineSinglePhysical.lean) constructs
the corresponding transcript reader. [Single.Ready.panel](IntervalSums/MachineSinglePanel.lean)
handles the panel. [GramLP.mainLocal and mainCoded](IntervalSums/MachineLPMain.lean)
combine the main tests given machines for the frame columns.

[GramLP.mainLocal_pt and mainCoded_pt](IntervalSums/MachineLPMainPT.lean)
construct these frame columns. [GramLP.supLocal and supCoded](IntervalSums/MachineYieldFinal.lean)
supply the supplemental tests. [GramLP.readers](IntervalSums/MachineGramReaders.lean)
combines both sets of tests with the score readers. This proves the
reader hypothesis in [GramLP.matrixTapes](IntervalSums/MachineGramBudgetTapes.lean)
and gives [GramLP.rawTapes](IntervalSums/MachineGramFull.lean).

## Prescribed endpoints

[GramLP.Endpoint.tapes](IntervalSums/MachineEndTapes.lean) proves the
size and time bounds of Corollary 6. Let $A$ be the maximum, over the
heights in the computed scale table, of the number of distinct endpoint
cuts at one height. Replace $n$ by $A$ in $\beta$ at the start of this
guide. The polynomial factor still uses the entire instance.
[Endpoint.width_pt](IntervalSums/MachineEndWidth.lean) computes $A$ by
combining the left and right endpoints at each occupied height and
removing duplicates before counting. A bound on the number of queries
or on the union of all endpoints is therefore sufficient. The machine
receives neither bound.

For $M$ equal to the order chosen with $A$ in place of $n$, there are
three cases.

1. If $M^2>Q$, the cap at $Q$ pays for the ordinary construction.
2. If the order for $n$ is at most $M+1$, changing the order costs a
   constant factor in the exponent.
3. Otherwise the [switch](IntervalSums/MachineEndSwitch.lean) gives
   $A/Q\le 2^M<n/Q$. A temporary exponent $M$ selects the weighted
   construction of order $M$.

In the last case the [temporary input](IntervalSums/MachineEndRequest.lean)
assigns mass one to the first incident query for each anchor at a given
height and zero to all unchosen queries. A query chosen twice has mass
one. The mass at any height is at most $A$, and every anchor has an
incident query of unit mass. This gives
[exact membership and zero ambiguity](IntervalSums/MachineAnchorExact.lean).
[Request.anchor_formulation](IntervalSums/MachineSparseRequest.lean)
proves both inclusions for the original norm and the original masses.
[Endpoint.transfer](IntervalSums/MachineEndRate.lean) gives the rate
comparison in all three cases. [Endpoint.Run](IntervalSums/MachineEndTime.lean)
specifies the printed matrix, the time bound, and the space at each
prefix of the run.

## The common LP

[JointLP.rawTapes](IntervalSums/MachineJointLPFull.lean) applies the scalar
construction to the graph produced by the vector construction. Each
expanded arc has one name shared by the two parts of the output. The
first part gives the projection, vector scores and failure budget. The
second gives the matrix for the scalar scores. The
[output specification](IntervalSums/MachineJointLPSolve.lean) proves both
inclusions under one distribution. The
[time bound](IntervalSums/MachineJointLPTime.lean) multiplies the bounds
for the two constructions, with independent accuracies and norms.
[JointLP.rationalTapes](IntervalSums/MachineJointLPRationalFull.lean)
starts with the rational exponents themselves. Each exponent can also
be the code for the maximum norm.

## Adaptive cuts, capacities and service

[Adaptive.tapes](IntervalSums/AdaptiveTapes.lean) bounds the time for a query, a split and an insertion in terms of the length of each input, including a binary multiplicity. [AdaptiveScale.Carry.tapes](IntervalSums/AdaptiveScaleOnline.lean) gives separate bounds for initialization, a single change of scale, a pivot and a whole branch. Initialization and the whole-branch bound also count the number of grid levels.

[Adaptive.Cap.capacity_tapes](IntervalSums/AdaptiveCapUniform.lean) constructs the sparse capacity lift from a recursion with local batch rules. For Theorem 17 and Corollary 18, [ReportRaw](IntervalSums/ReportTapes.lean) supplies separate programs for the LP, the one-objective grammar and the recovered solution. The input length is the number of bits on the input tape. The [proof guide](Adaptive.md) gives the encodings, the dependence on the parameters and the precise role of the supplied score evaluator.

## Reuse and verification

The natural fields and the prefix reader adapt the Apache-licensed
[WTAP interface](https://github.com/Alimi-Moemke-Research/wtap-lean/blob/6df0fc79ac653f3561065491e1ebe4af4421e2c4/Uniform/Frontier/Interface.lean)
and [codec](https://github.com/Alimi-Moemke-Research/wtap-lean/blob/6df0fc79ac653f3561065491e1ebe4af4421e2c4/Uniform/Frontier/Codec.lean).
The [license text](LICENSE) accompanies the adaptation.

[WTAP's tidy machine](https://github.com/Alimi-Moemke-Research/wtap-lean/blob/6df0fc79ac653f3561065491e1ebe4af4421e2c4/Uniform/Frontier/Tidy.lean)
and [MAP's polynomial time contract](https://github.com/Alimi-Moemke-Research/map-lean/blob/d1fac5a05e76a8e84a28f5813fb21806037dd7a6/Challenge.lean)
use the Cslib multitape development in Lean 4.37. The interval project pins
Lean 4.28. The local machine semantics and simulation proof use the standard
library of this version. No equivalence to a Cslib machine is assumed.

Build the entry points from the repository root with

```sh
lake build IntervalSums.MachineGramFull IntervalSums.MachineScalarSolve
lake build IntervalSums.MachineEndTapes IntervalSums.MachineWordsWidth
lake build IntervalSums.MachineVectorNamedTapes IntervalSums.MachineDyadicSolve
lake build IntervalSums.MachineJointLPRationalFull IntervalSums.MachineJointSolve
lake build IntervalSums.AdaptiveTapes IntervalSums.AdaptiveScaleOnline
lake build IntervalSums.AdaptiveCapUniform IntervalSums.ReportTapes
```

Unqualified machine names above are relative to the namespace `IntervalSums.Machine`.
