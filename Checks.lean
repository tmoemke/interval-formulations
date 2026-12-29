/- SPDX-License-Identifier: Apache-2.0 -/
module

import IntervalSums
meta import IntervalSums
import all Lean.Util.CollectAxioms
public meta import Lean.Elab.Command

/-!
Run `lake env lean Checks.lean` after building the library.

The normal import exercises the public interface and the meta import lets
`#eval` run the machine tests. For the axiom audit, load every dependency of
`IntervalSums` at the private level, so even an unused private lemma is checked.
Traverse the proof bodies with one shared cache, starting without precomputed
lists of axioms from the exported interface.
-/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← importModules #[{module := `IntervalSums}] {} (level := .private)
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `Cli then
      throwError "Unexpected import of {mod} in the proof closure"
    if mod.getRoot == `IntervalSums then
      for ci in data.constants do
        if ci.isAxiom then throwError "Project axiom {ci.name}"
        if let .thmInfo _ := ci then names := names.push ci.name
  if names.isEmpty then throwError "No project theorems found"
  let (_, s) := ((names.forM (CollectAxioms.collect fun _ _ => none)).run env).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {names.size} theorem declarations. Axioms used: {s.axioms.toArray}"

open Lean in
/-- Check the exported names without retraversing their entire proof closures. -/
elab "#check_exports " exports:ident+ : command => do
  let env ← getEnv
  for x in exports do
    unless (env.find? x.getId).isSome do
      throwErrorAt x "Missing declaration {x.getId}"
  logInfo m!"Found {exports.size} expected declarations."

#check_exports
  IntervalSums.Machine.GramLP.Endpoint.tapes
  IntervalSums.Machine.GramLP.Endpoint.prescribed
  IntervalSums.Machine.GramLP.Endpoint.by_queries
  IntervalSums.Machine.GramLP.Endpoint.width_pt
  IntervalSums.Machine.GramLP.Endpoint.width_valid
  IntervalSums.Machine.GramLP.Endpoint.width_bounds
  IntervalSums.Machine.GramLP.Endpoint.change_pt
  IntervalSums.Machine.GramLP.Endpoint.construct
  IntervalSums.Machine.GramLP.Endpoint.transfer
  IntervalSums.Machine.GramLP.Endpoint.Run
  IntervalSums.Machine.GramLP.Endpoint.Result
  IntervalSums.Machine.GramLP.Request.representative_exact
  IntervalSums.Machine.GramLP.Request.anchor_formulation
  IntervalSums.Machine.GramLP.representativeRows
  IntervalSums.Machine.JointLP.rationalTapes
  IntervalSums.Machine.VectorLP.namedTapes
  IntervalSums.Machine.Words.Lists.width_le
  IntervalSums.Machine.Words.Lists.joint_width_le
  IntervalSums.Machine.Words.Lists.Input.tapes_width
  IntervalSums.Machine.GramLP.mainLocal_pt
  IntervalSums.Machine.GramLP.mainCoded_pt
  IntervalSums.Machine.GramLP.supLocal
  IntervalSums.Machine.GramLP.supCoded
  IntervalSums.Machine.GramLP.siteLocal
  IntervalSums.Machine.GramLP.siteCoded
  IntervalSums.Machine.GramLP.jointReady
  IntervalSums.Machine.GramLP.pairAux
  IntervalSums.Machine.GramLP.joinLocal
  IntervalSums.Machine.GramLP.joinCoded
  IntervalSums.Machine.GramLP.bindReaders
  IntervalSums.Machine.GramLP.readers
  IntervalSums.Machine.GramLP.rawTapes
  IntervalSums.Machine.JointLP.rawTapes
  IntervalSums.Machine.VectorLP.rationalTapes
  IntervalSums.Machine.Physical.rows_pt
  IntervalSums.Machine.Physical.descriptors_pt
  IntervalSums.Machine.Physical.Walk.values_pt
  IntervalSums.Machine.Physical.Walk.onto
  IntervalSums.Machine.Physical.Cursor.order_pt
  IntervalSums.Machine.Physical.Cursor.ancestor_pt
  IntervalSums.Machine.Physical.markings_pt
  IntervalSums.Machine.Physical.smalls_pt
  IntervalSums.Machine.GramLP.mainLocal
  IntervalSums.Machine.GramLP.mainCoded
  IntervalSums.Machine.GramLP.fees
  IntervalSums.Machine.GramLP.overlap
  IntervalSums.Machine.Single.Ready.reader
  IntervalSums.Machine.Single.Ready.transcript
  IntervalSums.Machine.Single.Ready.panel
  IntervalSums.Machine.GramLP.reportedLocal
  IntervalSums.Machine.GramLP.reportedCoded
  IntervalSums.Machine.GramLP.allocation_pt
  IntervalSums.Machine.Gate.slot_pt
  IntervalSums.Machine.Gate.skeleton_pt
  IntervalSums.Machine.Single.Ready.rawTest
  IntervalSums.Machine.Single.Ready.choiceTest
  IntervalSums.Machine.Physical.Forest.generate
  IntervalSums.Machine.Physical.Forest.valid
  IntervalSums.Machine.JointLP.tapes
  IntervalSums.Machine.PT.bitRows
  IntervalSums.Machine.GramLP.headers_pt
  IntervalSums.Machine.GramLP.skeletons_pt
  IntervalSums.Machine.GramLP.scripts_pt
  IntervalSums.Machine.GramLP.matrixTapes
  IntervalSums.Machine.GramLP.matrix_pt
  IntervalSums.Machine.GramLP.genPhysical
  IntervalSums.Machine.GramLP.sources_pt
  IntervalSums.Machine.Physical.row_inj
  IntervalSums.Machine.PT.sigmaNames
  IntervalSums.Machine.GramLP.compile_pt
  IntervalSums.Machine.GramLP.grammar
  IntervalSums.Machine.GramLP.verified
  IntervalSums.Machine.GramLP.bLocal
  IntervalSums.Machine.GramLP.bCoded
  IntervalSums.Machine.GramLP.genHeaders
  IntervalSums.Machine.GramLP.genSkeletons
  IntervalSums.Machine.GramLP.prime_pt
  IntervalSums.Machine.GramLP.genSeeds
  IntervalSums.Machine.GramLP.genPatterns
  IntervalSums.Machine.Single.Prepared.productOf
  IntervalSums.Machine.Single.tests_family
  IntervalSums.Machine.Probes.check_pt
  IntervalSums.Machine.Probes.trace_pt
  IntervalSums.Machine.PT.dedupRows
  IntervalSums.Machine.Joint.tapes
  IntervalSums.Machine.Joint.solve
  IntervalSums.Machine.GramLP.coordinate
  IntervalSums.Machine.GramLP.useMass
  IntervalSums.Machine.GramLP.useLocal
  IntervalSums.Machine.GramLP.tapes
  IntervalSums.Machine.LPPT.tuples_pt
  IntervalSums.Machine.Single.readers_pt
  IntervalSums.Machine.ScalarRaw.solveTapes
  IntervalSums.Machine.ScalarRaw.Request.correct
  IntervalSums.Machine.ScalarRaw.Request.cached
  IntervalSums.Machine.ScalarRaw.result_pt
  IntervalSums.Machine.ScalarRaw.build_pt
  IntervalSums.Machine.ScalarRaw.production_pt
  IntervalSums.Machine.ScalarRaw.localChecks
  IntervalSums.Machine.ScalarRaw.tuples_pt
  IntervalSums.Machine.PT.rules
  IntervalSums.Machine.ScalarRaw.legal
  IntervalSums.Machine.ScalarRaw.root
  IntervalSums.Machine.Catalog.tables
  IntervalSums.Machine.Catalog.tags_pt
  IntervalSums.Machine.Catalog.rows_pt
  IntervalSums.Machine.Catalog.source_inj
  IntervalSums.Machine.Common.uniform
  IntervalSums.Machine.Common.Data.nodup
  IntervalSums.Machine.ScalarRaw.ordRule
  IntervalSums.Machine.ScalarRaw.ordRoot
  IntervalSums.Machine.ScalarRaw.tapes
  IntervalSums.Machine.PT.priceTag
  IntervalSums.Machine.VectorLP.tapes
  IntervalSums.Machine.VectorLP.Sparse.decode
  IntervalSums.Machine.VectorLP.Sparse.projection_unique
  IntervalSums.Machine.VectorBudget.atTapes
  IntervalSums.Machine.VectorBudget.canonicalRows
  IntervalSums.Machine.Catalog.pi_pt
  IntervalSums.Machine.PT.depProduct
  IntervalSums.Machine.PT.filterMapRows
  IntervalSums.Machine.TreeDP.solve_pt
  IntervalSums.Machine.TreeDP.tapes
  IntervalSums.Machine.TreeDP.scalar_pt
  IntervalSums.Machine.TreeDP.scalar_tapes
  IntervalSums.Machine.ScalePT.tapes
  IntervalSums.Machine.PT.dataTable
  IntervalSums.Machine.Words.Signed.rawTapes
  IntervalSums.Machine.Words.Signed.rawCombined
  IntervalSums.Machine.Words.Signed.rawSize_le
  IntervalSums.Machine.PT.foldRight
  IntervalSums.Machine.PT.sort
  IntervalSums.Machine.Path.Counter.graph_pt
  IntervalSums.Machine.Path.Counter.option_pt
  IntervalSums.Machine.Words.Signed.solve_pt
  IntervalSums.Machine.Words.Signed.tapes
  IntervalSums.Machine.Dyadic.separatedTapes
  IntervalSums.Machine.ReaderData.build_eq
  IntervalSums.Machine.ReaderData.tapes
  IntervalSums.Machine.ReaderData.input_le
  IntervalSums.Machine.ReaderData.Universal.formulation
  IntervalSums.Signed.Gram.Grammar.Work.readerTapes
  IntervalSums.Machine.PT.nth
  IntervalSums.Machine.PT.indirect
  IntervalSums.Machine.Path.Counter.correct
  IntervalSums.Machine.Path.Counter.edges_from_bits
  IntervalSums.Machine.Path.Project.project_pt
  IntervalSums.Machine.Words.Reward.from_tables
  IntervalSums.Machine.Dyadic.graphTapes
  IntervalSums.Machine.Dyadic.signedWidthPT
  IntervalSums.Machine.PT.product
  IntervalSums.Machine.PT.mapTable
  IntervalSums.Machine.PT.filterTable
  IntervalSums.Machine.ReaderData.build_pt
  IntervalSums.Machine.ReaderData.uniform
  IntervalSums.Machine.Dyadic.generate
  IntervalSums.Machine.Dyadic.signedTapes
  IntervalSums.Machine.Dyadic.Source.pt
  IntervalSums.Machine.Dyadic.Source.tapes
  IntervalSums.Machine.PT.cutCopies
  IntervalSums.Machine.PT.cutPrecision
  IntervalSums.Machine.PT.cutLevel
  IntervalSums.Machine.PT.cutResolution
  IntervalSums.Machine.Words.Generate.pt
  IntervalSums.Machine.Words.Lists.Input.tapes
  IntervalSums.Machine.Path.Compile.solve_pt
  IntervalSums.Machine.Path.Compile.tapes
  IntervalSums.Machine.Path.Solve.tapes
  IntervalSums.Machine.Path.Solve.answer_injective
  IntervalSums.Machine.Path.Digits.extract_run
  IntervalSums.Machine.Named.tapes
  IntervalSums.Machine.Named.plan_input
  IntervalSums.Machine.Named.Plan.compile_pt
  IntervalSums.Machine.PT.lookup
  IntervalSums.Machine.PT.address
  IntervalSums.Machine.PT.absRat
  IntervalSums.Machine.PT.mulRat
  IntervalSums.Machine.PT.addRat
  IntervalSums.Machine.PT.divRat
  IntervalSums.Machine.PT.leRat
  IntervalSums.Machine.PT.sumMapRat
  IntervalSums.Machine.PT.dotRat
  IntervalSums.Machine.PT.divNat
  IntervalSums.Machine.PT.ceilRat
  IntervalSums.Machine.PT.ticksNat
  IntervalSums.Machine.PT.powTwo
  IntervalSums.Machine.PT.tapes
  IntervalSums.Machine.PT.pair
  IntervalSums.Machine.PT.split
  IntervalSums.Machine.PT.iter
  IntervalSums.Machine.PT.fold
  IntervalSums.Machine.PT.collect
  IntervalSums.Machine.PT.tabulate
  IntervalSums.Machine.PT.schedule
  IntervalSums.Machine.Words.candidate_words
  IntervalSums.Machine.Words.Decode.tapes
  IntervalSums.Machine.Words.candidates_pt
  IntervalSums.CutSize.counts
  IntervalSums.CutSize.formulation
  IntervalSums.CutSize.uniform
  IntervalSums.CutSize.joint
  IntervalSums.CutSize.signed_edges
  IntervalSums.CutSize.signed_width
  IntervalSums.CutCounters.prefix_hits
  IntervalSums.CutCounters.dyadic_hits_nested
  IntervalSums.CutCounters.rowFailures_zero_iff_tests
  IntervalSums.CutCounters.rowFailures_zero_iff_exact
  IntervalSums.CutCounters.same_total
  IntervalSums.CutCounters.zero_failure_error
  IntervalSums.CutCounters.rowFailures_le_twice
  IntervalSums.CutCounters.rounded_failures_le
  IntervalSums.CutCounters.grid_threshold_mono
  IntervalSums.CutCounters.offset_decode
  IntervalSums.CutCounters.offset_bound
  IntervalSums.CutCounters.level_adjacent
  IntervalSums.CutCharge.sum_decay
  IntervalSums.CutCharge.gap_next
  IntervalSums.CutCharge.incidence_le
  IntervalSums.CutCharge.Direction.overlap_le
  IntervalSums.CutCharge.Direction.bounds_of_thresholds
  IntervalSums.CutCharge.Direction.price_le
  IntervalSums.CutCharge.both_directions
  IntervalSums.CutCharge.counter_price
  IntervalSums.CutVector.of_lipschitz
  IntervalSums.CutVector.mean_moment
  IntervalSums.CutVector.approximation_of_counts
  IntervalSums.CutVector.penalized_best
  IntervalSums.CutVector.grouped_coordinate_error
  IntervalSums.CutVector.dyadic_coordinate_error
  IntervalSums.CutVector.priced_charge
  IntervalSums.CutVector.approximation_uniform
  IntervalSums.CutCompose.project_hull
  IntervalSums.CutCompose.compose
  IntervalSums.CutCompose.joint_of_witnesses
  IntervalSums.CutCompose.joint_uniform
  IntervalSums.CutCompose.signed_path
  IntervalSums.CutCounterLower.atCut_eq
  IntervalSums.CutCounterLower.wrong_implies_failure
  IntervalSums.CutCounterLower.counter_width_moment_log
  IntervalSums.CutCounterLower.counter_width_real_log
  IntervalSums.CutCounterLower.counter_width_uniform_log
  IntervalSums.CutCode.Rank.recover_bits
  IntervalSums.CutCode.length_candidates
  IntervalSums.CutCode.rows_mem_candidates
  IntervalSums.CutCode.fixed_length
  IntervalSums.CutCode.fixed_injective
  IntervalSums.CutCode.readCounter_rows
  IntervalSums.CutLifetime.lastCut_spec
  IntervalSums.CutLifetime.ordinal_location
  IntervalSums.CutLifetime.lifetime_recent
  IntervalSums.CutLifetime.nested_locations
  IntervalSums.CutLifetime.count_positions
  IntervalSums.CutOrdinal.selected_split
  IntervalSums.CutMass.total_real
  IntervalSums.CutMass.threshold_decode
  IntervalSums.CutMass.gap_adjacent
  IntervalSums.CutMass.threshold_error
  IntervalSums.CutMass.bounds_of_integer_tests
  IntervalSums.CutEntry.Data.decode_records
  IntervalSums.CutEntry.length_lists
  IntervalSums.CutEntry.pair_mem
  IntervalSums.CutExtra.failures_le_ever
  IntervalSums.CutIncidence.incidences_eq
  IntervalSums.CutIncidence.bounds
  IntervalSums.CutGroups.failures_subsequence
  IntervalSums.CutGroups.rowFailures_subsequence
  IntervalSums.CutGroups.grouped_row
  IntervalSums.CutGroups.stride_rowFailures
  IntervalSums.CutReflect.flip_flip
  IntervalSums.CutReflect.p_flip
  IntervalSums.CutReflect.rowFailures_flip
  IntervalSums.CutReflect.strideFailures
  IntervalSums.CutLists.cost_le
  IntervalSums.CutLists.direction_bounds
  IntervalSums.CutLists.lists_at_precision
  IntervalSums.CutLists.precision
  IntervalSums.CutLists.counter_lists
  IntervalSums.CutLists.lists_at_precision_explicit
  IntervalSums.CutTables.length_tables
  IntervalSums.CutTables.tables_spec
  IntervalSums.CutDyadic.height_eq
  IntervalSums.CutDyadic.resolution_eq
  IntervalSums.CutDyadic.level_eq
  IntervalSums.CutDyadic.precision_eq
  IntervalSums.CutDyadic.copies_eq
  IntervalSums.CutPaths.witnesses_of_tables
  IntervalSums.CutGraph.Rational.signed_of_best
  IntervalSums.CutConstruct.width_eq
  IntervalSums.CutConstruct.stride
  IntervalSums.CutConstruct.witnesses
  IntervalSums.CutConstruct.signed
  IntervalSums.CutConstruct.finite
  IntervalSums.CutConstruct.Problem.represents
  IntervalSums.CutConstruct.Problem.correct
  IntervalSums.CutConstruct.Problem.none_iff
  IntervalSums.CutStrideLists.all_strides
  IntervalSums.CutStrideLists.stride_lists
  IntervalSums.CutStrideLists.dyadic_lists
  IntervalSums.CutRead.zero_each
  IntervalSums.CutRead.read
  IntervalSums.CutPaths.choose_indices
  IntervalSums.CutPaths.witnesses
  IntervalSums.CutFormulation.Instance.error
  IntervalSums.CutFormulation.Instance.extend
  IntervalSums.CutFormulation.Instance.finite
  IntervalSums.CutFormulation.Instance.signed
  IntervalSums.CutFormulation.Instance.joint
  IntervalSums.CutStreams.length_product
  IntervalSums.CutStreams.mem_product
  IntervalSums.CutStreams.incidence_sum
  IntervalSums.CutStreams.total_price
  IntervalSums.CutStreams.product_guarantee
  IntervalSums.CutStreams.simultaneous
  IntervalSums.CutStreams.Guarantee.bounded_degree
  IntervalSums.CutStable.rowFailures_eq
  IntervalSums.CutStable.window
  IntervalSums.CutStable.passing
  IntervalSums.CutStable.changes_le
  IntervalSums.CutStable.every_history
  IntervalSums.CutStable.priced_decisions
  IntervalSums.CutRelative.raw_eq
  IntervalSums.CutRelative.start_lt
  IntervalSums.CutRelative.lastCut_eq
  IntervalSums.CutRelative.base_gt
  IntervalSums.CutRelative.decode_ok
  IntervalSums.CutRelative.simultaneous
  IntervalSums.CutRelative.relative_width_moment
  IntervalSums.CutRelative.relative_width_real
  IntervalSums.CutRelative.relative_width_uniform
  IntervalSums.CutRelative.logSize_bounds
  IntervalSums.CutRelative.simultaneous_log
  IntervalSums.CutRelative.relative_width_real_log
  IntervalSums.CutRelative.relative_width_uniform_log
  IntervalSums.CutUniform.card_records
  IntervalSums.CutUniform.decode_history
  IntervalSums.CutUniform.length_candidates
  IntervalSums.CutUniform.exactTrace_mem
  IntervalSums.CutUniform.exactTrace_pass
  IntervalSums.CutUniform.all_strides
  IntervalSums.CutUniform.dyadic_lists
  IntervalSums.CutUniformPaths.witnesses
  IntervalSums.CutFormulation.Instance.uniform_tables
  IntervalSums.CutFormulation.Instance.passing_error
  IntervalSums.CutFormulation.Instance.uniform
  IntervalSums.CutFormulation.Instance.joint_uniform
  IntervalSums.CutParameters.cover_spec
  IntervalSums.CutParameters.level_small
  IntervalSums.CutParameters.level_large
  IntervalSums.CutParameters.Data.endpoint_le
  IntervalSums.CutParameters.resolution_upper
  IntervalSums.CutParameters.resolution_error
  IntervalSums.CutParameters.uniform_bits
  IntervalSums.CutParameters.finite_bits
  IntervalSums.CutParameters.Data.best
  IntervalSums.CutParameters.Data.signed
  IntervalSums.CutParameters.state_count
  IntervalSums.CutLocal.localTests_empty
  IntervalSums.CutLocal.row_split
  IntervalSums.CutLocal.card_state
  IntervalSums.CutLocal.bad_eq
  IntervalSums.CutLocal.charge_eq
  IntervalSums.CutLocal.output_eq
  IntervalSums.CutLocal.card_edge
  IntervalSums.CutLocal.readout_eq
  IntervalSums.CutLocal.penalized_eq
  IntervalSums.CutLocal.joint
  IntervalSums.CutCommonWord.common_word
  IntervalSums.CutCommonWord.common_word_unique
  IntervalSums.CutCommonWord.additive
  IntervalSums.CutCommonWord.card_states
  IntervalSums.CutCommonWord.rule_card
  IntervalSums.CutCommonWord.common_word_layers
  IntervalSums.CutCommonWord.rule_card_layers
  IntervalSums.CutCommonWord.Grammar.Feasible.avg_total
  IntervalSums.CutCommonWord.Grammar.of_law
  IntervalSums.CutCommonWord.Grammar.formulation
  IntervalSums.CutCommonWord.common_formulation
  IntervalSums.CutGraph.Base.legal_iff
  IntervalSums.CutGraph.Base.passing_iff
  IntervalSums.CutGraph.Base.transition_injective
  IntervalSums.CutGraph.card_vertices
  IntervalSums.CutGraph.card_variables
  IntervalSums.CutGraph.Layered.unitFlow_eq
  IntervalSums.CutGraph.Layered.UnitFlow.positive_path
  IntervalSums.CutGraph.Layered.UnitFlow.decomposition
  IntervalSums.CutGraph.Base.finite_eq
  IntervalSums.CutGraph.Base.uniform_eq
  IntervalSums.CutGraph.rows
  IntervalSums.CutGraph.compact_uniform
  IntervalSums.CutGraph.compact
  IntervalSums.CutGraph.Longest.table_length
  IntervalSums.CutGraph.Longest.dominates
  IntervalSums.CutGraph.Layered.longest_spec
  IntervalSums.CutGraph.Layered.run_integer
  IntervalSums.CutGraph.Enumeration.edges_length
  IntervalSums.CutGraph.Enumeration.edges_complete
  IntervalSums.CutGraph.Base.checkExpansion_spec
  IntervalSums.CutGraph.Base.signed_longest
  IntervalSums.CutGraph.Base.signed_longest_integer
  IntervalSums.CutGraph.Rational.estimate_eq
  IntervalSums.CutGraph.Rational.reward_eq
  IntervalSums.CutGraph.Rational.signed
  IntervalSums.CutJoint.accepted
  IntervalSums.CutJoint.hull
  IntervalSums.CutJoint.read_eq
  IntervalSums.CutJoint.scalar_matrix
  IntervalSums.CutJoint.averaged
  IntervalSums.CutJoint.passing
  IntervalSums.CutJoint.joint_uniform
  IntervalSums.CutJoint.joint
  IntervalSums.CutJoint.payoff
  IntervalSums.CutJoint.signed
  IntervalSums.Optimization.rounded_optimization
  IntervalSums.Program.Implements.solve
  IntervalSums.mean_full_dist
  IntervalSums.binary_exact
  IntervalSums.Columns.simultaneous
  IntervalSums.Mixed.dual_exact
  IntervalSums.Mixed.Approx.reuse
  IntervalSums.Mixed.approx_iff_word_error
  IntervalSums.Flow.System.feasible_iff_realizes
  IntervalSums.Flow.weighted_flow
  IntervalSums.Flow.System.replacement
  IntervalSums.Lower.theorem_two
  IntervalSums.Lower.threshold_lift
  IntervalSums.Lower.parity_base
  IntervalSums.Lower.Endpoints.prescribed
  IntervalSums.Lower.arbitrary_length
  IntervalSums.Six.recover
  IntervalSums.Labels.recover
  IntervalSums.Labels.coarser
  IntervalSums.Comparison.comparison_by_prefix_tests
  IntervalSums.Flow.System.SamplingLaws.replace
  IntervalSums.Route.meeting
  IntervalSums.Ordinary.derivation_iff
  IntervalSums.Ordinary.transition_bound
  IntervalSums.Ordinary.projection_eq
  IntervalSums.Packets.state_size
  IntervalSums.Prices.balance
  IntervalSums.Anchor.construct
  IntervalSums.Prices.tree_balance
  IntervalSums.Prices.packed_price
  IntervalSums.Flow.System.solve_none_iff
  IntervalSums.Upper.size_bound
  IntervalSums.Protocol.accepts_iff
  IntervalSums.Compact.compact_dp
  IntervalSums.Upper.allocated_size
  IntervalSums.Compact.fixed_weights
  IntervalSums.ExactFlow.short
  IntervalSums.ExactFlow.short_bound
  IntervalSums.Compact.flow_size
  IntervalSums.Compact.visits_size
  IntervalSums.Instance.SameData.compact
  IntervalSums.Comparison.Batch.lift
  IntervalSums.Comparison.Batch.lift_forest
  IntervalSums.Comparison.Batch.Budget.lift
  IntervalSums.Comparison.Pivot.mean_charge
  IntervalSums.Comparison.Pivot.lift_selected
  IntervalSums.Comparison.Pivot.Slots.joint
  IntervalSums.Comparison.Pivot.label_balance
  IntervalSums.Comparison.Pivot.marginal
  IntervalSums.Upper.sparse_size
  IntervalSums.Flow.Transcript.Choice.realize
  IntervalSums.Protocol.finite_relay
  IntervalSums.AddressBound.formulation
  IntervalSums.Comparison.Pivot.Band.deletion
  IntervalSums.Comparison.Pivot.Band.joint
  IntervalSums.Comparison.Pivot.Band.label_balance
  IntervalSums.Comparison.Pivot.Band.marginal
  IntervalSums.Comparison.Pivot.Band.Cells.mean_charge
  IntervalSums.Comparison.Pivot.Band.Honest.truthfulRows
  IntervalSums.Comparison.Pivot.Band.Observation.joint
  IntervalSums.Labels.Multi.avg_balance
  IntervalSums.Comparison.Pivot.Band.Cells.transcript
  IntervalSums.Comparison.Pivot.Band.lift_selected
  IntervalSums.Comparison.Pivot.Band.Observation.good_section
  IntervalSums.Labels.Multi.Experiment.raw_good
  IntervalSums.Labels.Multi.Experiment.joint_balanced
  IntervalSums.Labels.Multi.mean_mismatch
  IntervalSums.Comparison.Pivot.Band.Cells.descriptor_transcript
  IntervalSums.Comparison.Pivot.Band.Observation.edge
  IntervalSums.Comparison.Pivot.Band.Observation.terminal
  IntervalSums.Comparison.Pivot.Band.Observation.terminal_total
  IntervalSums.Comparison.Pivot.Band.Cells.source_charge
  IntervalSums.Comparison.Pivot.Band.Route.read
  IntervalSums.Labels.Multi.sublist
  IntervalSums.Labels.Multi.coarser
  IntervalSums.Labels.Multi.joint_start
  IntervalSums.Labels.Multi.labeled_start
  IntervalSums.Comparison.Pivot.Band.Cells.Naming.row_bound
  IntervalSums.Anchor.Subdivision.Witness.read_value
  IntervalSums.Comparison.Pivot.Band.Full.charge
  IntervalSums.Comparison.Pivot.Band.physical_row_bound
  IntervalSums.Upper.physical_size
  IntervalSums.Anchor.Subdivision.Witness.physical_rank_bound
  IntervalSums.Comparison.Pivot.Band.Cells.pooled_charge
  IntervalSums.Comparison.Pivot.Band.MarkRoute.verifier
  IntervalSums.Comparison.Pivot.Band.MarkRoute.verified_cut
  IntervalSums.Comparison.Pivot.Band.MarkRoute.verified_mark
  IntervalSums.Comparison.Pivot.Band.Cells.retained_charge
  IntervalSums.Anchor.Subdivision.Witness.sampled_charge
  IntervalSums.Upper.ShortHeader.size
  IntervalSums.Anchor.Subdivision.Witness.Routed.charge
  IntervalSums.Anchor.Subdivision.Witness.Verifiers.of_sites
  IntervalSums.Anchor.Subdivision.Witness.localChecks_iff
  IntervalSums.Comparison.Pivot.Band.terminal_to_source
  IntervalSums.Comparison.Pivot.Band.CrossBudget.resize_visible
  IntervalSums.Anchor.Subdivision.Witness.sparse_iff
  IntervalSums.Anchor.Subdivision.Witness.single_visible
  IntervalSums.Anchor.Subdivision.Witness.Routed.verified_rank_bound
  IntervalSums.Comparison.Pivot.Band.Full.terminal_charge
  IntervalSums.Comparison.Pivot.Band.CrossBudget.balance_after_deletion
  IntervalSums.Comparison.Pivot.Band.Full.one_mark
  IntervalSums.Comparison.Pivot.Band.Full.atSource_path
  IntervalSums.Comparison.Pivot.Band.PathData.Arms.reaches
  IntervalSums.Upper.NamedKey.size
  IntervalSums.Labels.Multi.Panel.balance
  IntervalSums.Labels.Multi.Joint.Reads.bundle
  IntervalSums.Comparison.Pivot.Band.Indexed.local_reads
  IntervalSums.Anchor.Subdivision.Witness.feasible_joint
  IntervalSums.Comparison.Pivot.Band.Indexed.sourceRaw_mass_total
  IntervalSums.Signed.formulation
  IntervalSums.Signed.labels
  IntervalSums.Flow.System.signed_sample_iff
  IntervalSums.Signed.Sample.joint
  IntervalSums.Signed.round_of_sample
  IntervalSums.Signed.approximation
  IntervalSums.Signed.Source.charge_sum
  IntervalSums.Anchor.Subdivision.Witness.local_deterministic
  IntervalSums.Signed.point_labels
  IntervalSums.Upper.NamedKey.list_test
  IntervalSums.Upper.NamedKey.catalogue_size
  IntervalSums.Signed.Source.mismatch_average
  IntervalSums.Signed.Source.observable_gap
  IntervalSums.Signed.ShiftRows.penalty
  IntervalSums.Upper.NamedKey.active
  IntervalSums.Upper.NamedKey.Layout.draw
  IntervalSums.Upper.NamedKey.Layout.size
  IntervalSums.Upper.NamedKey.Program.inequalities
  IntervalSums.Upper.NamedKey.Program.linear
  IntervalSums.Upper.NamedKey.Program.shift_bound
  IntervalSums.Upper.NamedKey.Program.approximation
  IntervalSums.Signed.of_deletion
  IntervalSums.Signed.copy
  IntervalSums.Signed.start
  IntervalSums.Signed.discard_lists
  IntervalSums.Signed.terminal_bound
  IntervalSums.Signed.Observable.joint
  IntervalSums.Upper.NamedKey.Layout.Batch.observable
  IntervalSums.Upper.NamedKey.Layout.Edges.counts
  IntervalSums.Upper.NamedKey.Layout.Edges.shifts
  IntervalSums.Upper.NamedKey.Program.fromEdges
  IntervalSums.Upper.NamedKey.Program.empty
  IntervalSums.Upper.NamedKey.GridFit.Grid.all_lists
  IntervalSums.Upper.NamedKey.GridFit.probe
  IntervalSums.Upper.NamedKey.GridFit.copy
  IntervalSums.TurnRead.read
  IntervalSums.TurnRead.compact
  IntervalSums.TurnRead.sample
  IntervalSums.Upper.NamedKey.GridFit.dyadicLists
  IntervalSums.Upper.NamedKey.GridFit.Draw.tied
  IntervalSums.Upper.NamedKey.GridFit.Draw.parent_test
  IntervalSums.Upper.NamedKey.GridFit.Draw.child_test
  IntervalSums.Upper.NamedKey.GridFit.Draw.selection
  IntervalSums.Upper.NamedKey.GridFit.Section.realize
  IntervalSums.Upper.NamedKey.GridFit.Section.joint_test
  IntervalSums.Upper.NamedKey.Layout.Choices.merge_test
  IntervalSums.Upper.NamedKey.Layout.Choices.observable
  IntervalSums.Flow.Law.together_restrict
  IntervalSums.Upper.NamedKey.Layout.Roles.Restriction.joint
  IntervalSums.Upper.NamedKey.Layout.Assignment.edges
  IntervalSums.Upper.NamedKey.Layout.Contexts.counts
  IntervalSums.Upper.NamedKey.Program.turnPlan
  IntervalSums.Upper.NamedKey.Program.anchor
  IntervalSums.Ordinary.once
  IntervalSums.TurnRead.pick_once
  IntervalSums.TurnRead.occupied
  IntervalSums.Anchor.Subdivision.Witness.trace_iff_terminal
  IntervalSums.Anchor.Subdivision.Witness.trace_iff_children
  IntervalSums.Comparison.Pivot.Band.MarkRoute.verification_card
  IntervalSums.Upper.NamedKey.GridFit.PairAddress.realizeAt
  IntervalSums.Upper.NamedKey.GridFit.PairAddress.realizeUnaryAt
  IntervalSums.Upper.NamedKey.GridFit.PairAddress.realizeLastAt
  IntervalSums.Upper.NamedKey.GridFit.PairAddress.realizeEarlyAt
  IntervalSums.Upper.NamedKey.GridFit.PairAddress.terminal_score
  IntervalSums.Upper.NamedKey.GridFit.Target.at_start
  IntervalSums.Upper.NamedKey.GridFit.Target.balanced
  IntervalSums.Upper.NamedKey.PatternRoles.Schedule.address_port
  IntervalSums.Upper.NamedKey.PatternRoles.Watch.card
  IntervalSums.Upper.NamedKey.PatternRoles.Watch.shared
  IntervalSums.Upper.NamedKey.PatternRoles.Watch.tied
  IntervalSums.Upper.NamedKey.PatternRoles.Parallel.Routing.port_test
  IntervalSums.Upper.NamedKey.PatternRoles.Parallel.Routing.fixed
  IntervalSums.Upper.NamedKey.Layout.Edges.fixed
  IntervalSums.Upper.NamedKey.GridFit.CatalogueData.plan
  IntervalSums.Upper.NamedKey.GridFit.Size.inequalities
  IntervalSums.Upper.NamedKey.PatternRoles.Installation.truthful
  IntervalSums.Upper.NamedKey.PatternRoles.Installation.same_layout
  IntervalSums.Upper.NamedKey.GridFit.CatalogueData.fixed
  IntervalSums.Upper.NamedKey.GridFit.Size.all_positions
  IntervalSums.Upper.NamedKey.ExpandedPositions.decode_blocks
  IntervalSums.Upper.NamedKey.ExpandedPositions.Placement.point_eq
  IntervalSums.Upper.NamedKey.GridFit.Target.balanced_point
  IntervalSums.Upper.NamedKey.PatternRoles.Schedule.reserve_port_change
  IntervalSums.Upper.NamedKey.PatternRoles.Installation.select_truthful
  IntervalSums.Upper.NamedKey.GridFit.Target.finite_wire
  IntervalSums.Upper.NamedKey.GridFit.Target.across_balanced
  IntervalSums.Upper.NamedKey.PatternRoles.Watch.shared_contexts
  IntervalSums.Upper.NamedKey.PatternRoles.Watch.tied_point
  IntervalSums.Upper.NamedKey.PatternRoles.Supply.schedule_layout
  IntervalSums.Upper.NamedKey.PatternRoles.Supply.select_truthful
  IntervalSums.Upper.NamedKey.ExpandedPositions.Placement.grid_value
  IntervalSums.Upper.NamedKey.ExpandedPositions.Placement.transcript
  IntervalSums.Upper.NamedKey.ExpandedPositions.Heights.tied_weight
  IntervalSums.RankData.extreme
  IntervalSums.RankData.arm_multiplicity
  IntervalSums.RankData.down_multiplicity
  IntervalSums.Upper.NamedKey.ExpandedPositions.Crossing.canonical_along
  IntervalSums.Upper.NamedKey.DownSlots.Visit.memory_subset
  IntervalSums.RankData.Paths.enabled
  IntervalSums.RankData.Cuts.arm_ref
  IntervalSums.RankData.Cuts.assigned
  IntervalSums.RankData.Cuts.grid_assigned
  IntervalSums.RankData.Cuts.enabled
  IntervalSums.RankData.Cuts.path_point
  IntervalSums.RankData.Cuts.grid_point
  IntervalSums.RankData.Cuts.grid_edge
  IntervalSums.RankData.Canonical.correct
  IntervalSums.Decorated.canonical_occurrence
  IntervalSums.TurnRead.occupied_memory_cuts
  IntervalSums.TurnRead.Physical.every_path
  IntervalSums.TurnRead.Physical.linked
  IntervalSums.TurnRead.Physical.fixed
  IntervalSums.TurnRead.Physical.covered
  IntervalSums.Upper.NamedKey.ExpandedPositions.Heights.policy_sum
  IntervalSums.Upper.NamedKey.PatternRoles.Schedule.address_parent_on
  IntervalSums.RankData.Cuts.cells_eq
  IntervalSums.RankData.Cuts.same_pattern
  IntervalSums.RankData.Cuts.offers_parent
  IntervalSums.RankData.Cuts.chosen_source
  IntervalSums.TurnRead.Physical.certified_edge
  IntervalSums.TurnRead.Physical.live_linked
  IntervalSums.TurnRead.Physical.ancestor_distance_meet
  IntervalSums.RankData.Cuts.start_path
  IntervalSums.RankData.Cuts.pathPolicy_eq
  IntervalSums.RankData.Cuts.start_vector
  IntervalSums.TurnRead.Physical.installed_fixed
  IntervalSums.TurnRead.Physical.live_source
  IntervalSums.TurnRead.Physical.forecast_value
  IntervalSums.RankData.Cuts.arm_up_forecast
  IntervalSums.RankData.Cuts.arm_other_forecast
  IntervalSums.RankData.Cuts.switch_forecast
  IntervalSums.RankData.Cuts.down_all
  IntervalSums.TurnRead.Physical.down_edge
  IntervalSums.TurnRead.Physical.arm_edge
  IntervalSums.TurnRead.Physical.arm_meeting
  IntervalSums.TurnRead.Physical.arm_switch
  IntervalSums.TurnRead.port_unique
  IntervalSums.TurnRead.Physical.down_contexts
  IntervalSums.TurnRead.Physical.arm_contexts
  IntervalSums.Flow.System.Observation.transport
  IntervalSums.Upper.NamedKey.Layout.Experiment.Realization.annotate
  IntervalSums.Upper.NamedKey.GridFit.CatalogueData.joined
  IntervalSums.TurnRead.inherit_edge
  IntervalSums.Upper.NamedKey.GridFit.Envelope.congr_of_on
  IntervalSums.Upper.NamedKey.PatternRoles.pickPort_match
  IntervalSums.TurnRead.Physical.agree_trans
  IntervalSums.TurnRead.Physical.down_note
  IntervalSums.TurnRead.Physical.arm_note
  IntervalSums.Upper.NamedKey.GridFit.CatalogueData.noted_joined
  IntervalSums.Upper.NamedKey.GridFit.CatalogueData.notedPlan
  IntervalSums.TurnRead.Physical.reservedCode_edge_auto
  IntervalSums.TurnRead.Physical.reservedCode_start
  IntervalSums.TurnRead.Physical.listEdge_at
  IntervalSums.Upper.NamedKey.PatternRoles.Installation.port_report
  IntervalSums.TurnRead.Physical.portList_avg
  IntervalSums.Upper.NamedKey.PatternRoles.Parallel.Routing.realizeRaw
  IntervalSums.TurnRead.Physical.list_matches
  IntervalSums.TurnRead.Physical.list_report
  IntervalSums.Upper.NamedKey.PatternRoles.Parallel.Routing.sample_realize
  IntervalSums.TurnRead.Physical.runAt_realize
  IntervalSums.TurnRead.Physical.listPlan
  IntervalSums.TurnRead.Physical.listPlan_total
  IntervalSums.TurnRead.Physical.down_joined
  IntervalSums.TurnRead.Physical.arm_joined
  IntervalSums.TurnRead.Physical.list_matched
  IntervalSums.Upper.NamedKey.GridFit.CatalogueData.noted_anchor
  IntervalSums.Upper.NamedKey.GridFit.CatalogueData.noted_sample_witness
  IntervalSums.Upper.NamedKey.PatternRoles.Parallel.Routing.sample_kept
  IntervalSums.TurnRead.Physical.listPlan_fixed
  IntervalSums.TurnRead.Physical.saveProbe_selector
  IntervalSums.TurnRead.Physical.packet_fixed
  IntervalSums.TurnRead.Physical.packet_copy
  IntervalSums.TurnRead.Physical.data_joined
  IntervalSums.TurnRead.Physical.packet_witness
  IntervalSums.TurnRead.Physical.PacketWitness.join_matched
  IntervalSums.TurnRead.Physical.PacketWitness.join_certified
  IntervalSums.TurnRead.Physical.PacketWitness.join_address
  IntervalSums.TurnRead.Physical.packet_start_fixed
  IntervalSums.TurnRead.Physical.packet_discard
  IntervalSums.Flow.System.Valid.propagate
  IntervalSums.TurnRead.Physical.packet_seed
  IntervalSums.TurnRead.Physical.packet_nonzero
  IntervalSums.TurnRead.Physical.packet_copy_zero
  IntervalSums.TurnRead.Physical.signed_locations
  IntervalSums.TurnRead.Physical.seed_average
  IntervalSums.TurnRead.Physical.uniform_header
  IntervalSums.TurnRead.Physical.PacketWitness.partition_split
  IntervalSums.TurnRead.Physical.PacketWitness.weighted_unary
  IntervalSums.TurnRead.Physical.PacketWitness.child_probability
  IntervalSums.TurnRead.Physical.packet_initial_monotone
  IntervalSums.TurnRead.Physical.packet_shorten_monotone
  IntervalSums.Upper.NamedKey.GridFit.Lengths.initialCost_charge
  IntervalSums.Upper.NamedKey.GridFit.Lengths.shortenCost_charge
  IntervalSums.Flow.System.Feasible.roles_cancel
  IntervalSums.Flow.System.Feasible.roles_bound
  IntervalSums.TurnRead.Physical.packet_cancellation
  IntervalSums.TurnRead.Physical.packet_errors
  IntervalSums.TurnRead.Physical.packet_budget_avg
  IntervalSums.TurnRead.Physical.packet_renewal
  IntervalSums.TurnRead.Physical.PacketWitness.split_payment
  IntervalSums.Upper.NamedKey.PatternRoles.Reserved.sum_successors
  IntervalSums.Upper.NamedKey.GridFit.Target.pair_telescope
  IntervalSums.Upper.NamedKey.GridFit.Target.eval_rankCurve
  IntervalSums.TurnRead.Physical.packet_derivation
  IntervalSums.TurnRead.Physical.PacketWitness.copied_score
  IntervalSums.TurnRead.Physical.PacketWitness.selector_positive
  IntervalSums.TurnRead.Physical.eval_packetCurve_eq
  IntervalSums.TurnRead.Physical.band_value
  IntervalSums.TurnRead.Physical.copy_value
  IntervalSums.TurnRead.Physical.VerifierTree.terminal_mark
  IntervalSums.TurnRead.Physical.VerifierTree.terminal_coords
  IntervalSums.TurnRead.Physical.VerifierTree.selected_payment
  IntervalSums.TurnRead.Physical.VerifierTree.exitScore_eq
  IntervalSums.TurnRead.Physical.VerifierTree.sending_eq
  IntervalSums.TurnRead.Physical.VerifierTree.receiving_zero
  IntervalSums.TurnRead.Physical.VerifierTree.list_telescope
  IntervalSums.TurnRead.Physical.packet_replacement
  IntervalSums.Upper.NamedKey.PatternRoles.Point.read_checked
  IntervalSums.TurnRead.Physical.packet_proxy_bound
  IntervalSums.TurnRead.Physical.packet_budget_bound
  IntervalSums.TurnRead.Physical.packet_anchor
  IntervalSums.TurnRead.Physical.VerifierTree.startScore_target
  IntervalSums.TurnRead.Physical.VerifierTree.confirmed
  IntervalSums.TurnRead.Physical.VerifierTree.source_forecast
  IntervalSums.TurnRead.Physical.VerifierTree.exact_amount
  IntervalSums.TurnRead.Physical.VerifierTree.stopped_label
  IntervalSums.TurnRead.Physical.VerifierTree.startScore_proxyPayoff
  IntervalSums.TurnRead.Physical.VerifierTree.value_eq
  IntervalSums.TurnRead.Physical.packet_score_bound
  IntervalSums.TurnRead.Physical.VerifierTree.singleton_predicted
  IntervalSums.TurnRead.Physical.VerifierTree.target_unique
  IntervalSums.TurnRead.Physical.VerifierTree.exact_total
  IntervalSums.TurnRead.Physical.VerifierTree.crossing
  IntervalSums.TurnRead.Physical.VerifierTree.test_total
  IntervalSums.TurnRead.Physical.VerifierTree.mark_edge
  IntervalSums.TurnRead.Physical.VerifierTree.near_enabled
  IntervalSums.TurnRead.Physical.VerifierTree.predicted_true
  IntervalSums.TurnRead.Physical.VerifierTree.sampled_canonical
  IntervalSums.TurnRead.Physical.VerifierTree.mark_total
  IntervalSums.TurnRead.Physical.packet_mark_average
  IntervalSums.TurnRead.Physical.VerifierTree.mark_distance
  IntervalSums.Upper.NamedKey.GridFit.Origin.grouped_charge
  IntervalSums.TurnRead.Physical.VerifierTree.exact_physical
  IntervalSums.TurnRead.Physical.VerifierTree.sampled_rank_value
  IntervalSums.TurnRead.Physical.VerifierTree.mark_start
  IntervalSums.TurnRead.Physical.packet_pair_fresh
  IntervalSums.TurnRead.Physical.packet_policy_bound
  IntervalSums.TurnRead.Physical.packet_pair_bound
  IntervalSums.TurnRead.Physical.packet_exact_bound
  IntervalSums.TurnRead.Physical.VerifierTree.rawCharge_le
  IntervalSums.TurnRead.Physical.VerifierTree.target_proxy_raw
  IntervalSums.TurnRead.Physical.VerifierTree.target_raw_exact
  IntervalSums.TurnRead.Physical.VerifierTree.truthful_ranks
  IntervalSums.TurnRead.Physical.truthful_verifier
  IntervalSums.TurnRead.Physical.VerifierTree.true_total
  IntervalSums.TurnRead.Physical.truthful_seed
  IntervalSums.TurnRead.Physical.true_source_average
  IntervalSums.TurnRead.Physical.packet_score_raw_bound
  IntervalSums.TurnRead.Physical.packet_ambiguity_bound
  IntervalSums.TurnRead.Physical.packet_estimate_bound
  IntervalSums.TurnRead.Physical.packet_estimate_second_at
  IntervalSums.Upper.NamedKey.Program.augmented_approximation
  IntervalSums.TurnRead.Physical.true_score_avg
  IntervalSums.TurnRead.Physical.Direct.granted_le
  IntervalSums.TurnRead.Physical.Direct.signed_total
  IntervalSums.TurnRead.Physical.Direct.signed_budget
  IntervalSums.TurnRead.Physical.Direct.charges_bound
  IntervalSums.TurnRead.Physical.Direct.signed_loss
  IntervalSums.TurnRead.Physical.Direct.signed_first
  IntervalSums.TurnRead.Physical.truthful_joint
  IntervalSums.TurnRead.Physical.packet_both
  IntervalSums.TurnRead.Physical.common_approx
  IntervalSums.TurnRead.Physical.joint_linear
  IntervalSums.TurnRead.Physical.joint_approx
  IntervalSums.TurnRead.Physical.packet_columns_bound
  IntervalSums.TurnRead.Physical.Direct.size
  IntervalSums.TurnRead.Physical.all_lengths_approx
  IntervalSums.TurnRead.Physical.jointLP_of_size
  IntervalSums.TurnRead.Physical.joint_columns_bound
  IntervalSums.TurnRead.Physical.joint_equations_bound
  IntervalSums.TheoremOne.small
  IntervalSums.JointLP.formulation
  IntervalSums.JointLP.lower
  IntervalSums.JointLP.prescribed_lower
  IntervalSums.JointLP.target_lower
  IntervalSums.Corollary.small
  IntervalSums.Corollary.prescribed_small
  IntervalSums.Corollary.query_count_small
  IntervalSums.Corollary.arbitrary_length_small
  IntervalSums.Corollary.endpoints
  IntervalSums.Corollary.prescribed
  IntervalSums.Corollary.query_count
  IntervalSums.Corollary.arbitrary_length
  IntervalSums.EndpointMode.read_encode
  IntervalSums.EndpointMode.physical
  IntervalSums.Upper.Uniform.Incidences.cells_iff
  IntervalSums.Upper.Uniform.Incidences.loss_bound
  IntervalSums.Upper.Uniform.joint_test
  IntervalSums.Upper.Uniform.column_size
  IntervalSums.Upper.Uniform.one_seed
  IntervalSums.RankData.cover_pairs_le
  IntervalSums.TurnRead.Physical.Direct.Site.anchorMass_le
  IntervalSums.Upper.general_overhead
  IntervalSums.Upper.general_resources
  IntervalSums.TurnRead.Physical.Direct.restore_nonzero
  IntervalSums.TurnRead.Physical.Direct.small_size
  IntervalSums.TurnRead.Physical.Direct.Site.signed_loss_bound
  IntervalSums.TurnRead.Physical.Direct.Site.replace_congr
  IntervalSums.TurnRead.Physical.Direct.Site.mesh_fit
  IntervalSums.Upper.Uniform.skeleton_size
  IntervalSums.Upper.Uniform.location_bound
  IntervalSums.TurnRead.Physical.Direct.Site.rule_certified
  IntervalSums.Upper.Uniform.newKey_congr
  IntervalSums.TurnRead.Physical.Direct.Site.signed_coded_loss
  IntervalSums.TurnRead.Physical.Direct.signed_coded_budget_rows
  IntervalSums.Upper.NamedKey.GridFit.Family.joint
  IntervalSums.Upper.NamedKey.GridFit.Family.count
  IntervalSums.Upper.NamedKey.Program.compact_positive
  IntervalSums.Upper.NamedKey.Program.adaptiveLP
  IntervalSums.Upper.Uniform.table_size
  IntervalSums.Upper.Uniform.key_observable
  IntervalSums.Upper.Uniform.read_physical
  IntervalSums.Upper.Uniform.routes_eq
  IntervalSums.TurnRead.Physical.Direct.coded_charges_bound
  IntervalSums.TurnRead.Physical.Direct.signed_coded_payment
  IntervalSums.TurnRead.Physical.fixed_agrees
  IntervalSums.TurnRead.Physical.Direct.coded_diff_le
  IntervalSums.TurnRead.Physical.Direct.codedSlack_nonneg
  IntervalSums.TurnRead.Physical.fixed_positive
  IntervalSums.TurnRead.Physical.uniform_count
  IntervalSums.TurnRead.Physical.VerifierTree.sampled_coded
  IntervalSums.TurnRead.Physical.coded_joint
  IntervalSums.TurnRead.Physical.sampled_mark_bound
  IntervalSums.TurnRead.Physical.coded_second
  IntervalSums.TurnRead.Physical.uniform_joint
  IntervalSums.TheoremOne.uniform
  IntervalSums.TheoremOne.formulation
  IntervalSums.Corollary.arbitrary_length_formulation
  IntervalSums.Corollary.endpoints_formulation
  IntervalSums.Corollary.prescribed_formulation
  IntervalSums.Corollary.query_count_formulation
  IntervalSums.Signed.Gram.range_eq
  IntervalSums.Signed.Gram.formulation_rat
  IntervalSums.Signed.Gram.treeMatrix_correct
  IntervalSums.Signed.Gram.tree_jointLP
  IntervalSums.Flow.TreeGram.entry_ops
  IntervalSums.Enumerate.gaps_bound
  IntervalSums.Enumerate.rows_bound
  IntervalSums.Enumerate.packet_row_bound
  IntervalSums.Scale.Compression.prepend
  IntervalSums.Scale.Rational.compression
  IntervalSums.Scale.Rational.prepare_correct
  IntervalSums.Scale.Rational.for_instance
  IntervalSums.Enumerate.compact_generation
  IntervalSums.Flow.TreeGram.Automaton.readAt_value
  IntervalSums.Enumerate.word_correct
  IntervalSums.Enumerate.tuples_bound
  IntervalSums.Enumerate.allowed_iff
  IntervalSums.Enumerate.reader_injective
  IntervalSums.Enumerate.dyadic_eq
  IntervalSums.Flow.TreeGram.Automaton.readRank_value
  IntervalSums.Flow.TreeGram.entry_intermediate_fits
  IntervalSums.Signed.Gram.Grammar.compile
  IntervalSums.Enumerate.Coordinates.opens_iff
  IntervalSums.Enumerate.Coordinates.request_eq
  IntervalSums.Enumerate.Coordinates.judge
  IntervalSums.Enumerate.execute_correct
  IntervalSums.Enumerate.compact_work
  IntervalSums.Flow.TreeGram.decorated_nodes
  IntervalSums.Signed.Gram.Grammar.program_ops
  IntervalSums.Signed.Gram.Grammar.program_intermediate
  IntervalSums.Signed.Gram.Grammar.approximation
  IntervalSums.Enumerate.Data.correct
  IntervalSums.Enumerate.Data.prepared_eq
  IntervalSums.Enumerate.PriceData.price_eq
  IntervalSums.Enumerate.scan_storage
  IntervalSums.Enumerate.Bits.prepared_scale
  IntervalSums.Enumerate.PriceData.income_bits
  IntervalSums.Enumerate.Local.solve_eq
  IntervalSums.Enumerate.Local.each_visit
  IntervalSums.Enumerate.Local.visitOps_le
  IntervalSums.Enumerate.Counted.order_spec
  IntervalSums.Enumerate.Counted.pass_spec
  IntervalSums.Enumerate.Data.storage_within
  IntervalSums.Enumerate.Data.Size.storage
  IntervalSums.Signed.Gram.Incidence.reader_value
  IntervalSums.Signed.Gram.Incidence.standard
  IntervalSums.Signed.Gram.Incidence.coded
  IntervalSums.Enumerate.Counted.start_spec
  IntervalSums.Enumerate.Counted.transform_spec
  IntervalSums.Enumerate.Data.measured_eq
  IntervalSums.Enumerate.Data.arithmetic_time
  IntervalSums.Enumerate.PriceData.request_bits
  IntervalSums.Enumerate.Coordinates.request_index
  IntervalSums.Enumerate.Data.Size.fits
  IntervalSums.Enumerate.Data.bit_time
  IntervalSums.Enumerate.Data.cached_bit_time
  IntervalSums.Enumerate.Data.cached_eq
  IntervalSums.Enumerate.Turn.tuples_fit
  IntervalSums.Flow.TreeGram.Automaton.descendantBatch_value
  IntervalSums.Anchor.Subdivision.Slice.leaf_path_iff
  IntervalSums.Anchor.Subdivision.Slice.counts_iff
  IntervalSums.Anchor.Subdivision.Slice.gate_sum
  IntervalSums.Signed.Gram.Raw.states
  IntervalSums.Signed.Gram.Raw.machine_count
  IntervalSums.Anchor.Subdivision.Slice.Row.readerBelow_value
  IntervalSums.Anchor.Subdivision.Slice.Row.states_le
  IntervalSums.Signed.Gram.Raw.coordinate_eq
  IntervalSums.Signed.Gram.Raw.rational_count
  IntervalSums.Signed.Gram.Raw.certAt_eq
  IntervalSums.Signed.Gram.Raw.rootWidth_le
  IntervalSums.Signed.Gram.Raw.reported_bits
  IntervalSums.Signed.Gram.Literal.neighbor_value
  IntervalSums.Signed.Gram.Literal.reader_value
  IntervalSums.Signed.Gram.Literal.output_value
  IntervalSums.Signed.Gram.Raw.readerBelow_value
  IntervalSums.Signed.Gram.Incidence.siteTest_value
  IntervalSums.Signed.Gram.Incidence.feeTest_value
  IntervalSums.Signed.Gram.Literal.output_states
  IntervalSums.Signed.Gram.Literal.direct_value
  IntervalSums.Signed.Gram.Literal.direct_states
  IntervalSums.Signed.Gram.Literal.direct_fits
  IntervalSums.Signed.Gram.Literal.output_fits
  IntervalSums.Signed.Gram.Incidence.feeTest_weights
  IntervalSums.Signed.Gram.Incidence.siteTest_bits
  IntervalSums.Signed.Gram.Literal.candidate_value
  IntervalSums.Signed.Gram.divisor_le
  IntervalSums.Signed.Gram.Literal.reader_signs
  IntervalSums.Signed.Gram.Literal.direct_signs
  IntervalSums.Signed.Gram.Literal.output_weights
  IntervalSums.Signed.Gram.Test.signs_all
  IntervalSums.Signed.Gram.Raw.smallBelow_eq
  IntervalSums.Signed.Gram.Literal.rationalDirect_eq
  IntervalSums.Signed.Gram.Incidence.rationalSite_eq
  IntervalSums.Signed.Gram.Literal.pairReader_value
  IntervalSums.Signed.Gram.Literal.pairReader_states
  IntervalSums.Signed.Gram.Literal.joint_value
  IntervalSums.Signed.Gram.Incidence.overlap_value
  IntervalSums.Upper.NamedKey.GridFit.packet_bound
  IntervalSums.Signed.Gram.Literal.compressed_value
  IntervalSums.Signed.Gram.Literal.compressed_states
  IntervalSums.Signed.Gram.Literal.rationalJoint_eq
  IntervalSums.Signed.Gram.Literal.rationalCompressed_eq
  IntervalSums.Signed.Gram.Incidence.overlap_signs
  IntervalSums.Signed.Gram.Incidence.overlap_states
  IntervalSums.Signed.Gram.Literal.smallDirect_eq
  IntervalSums.Signed.Gram.Incidence.smallSite_eq
  IntervalSums.Anchor.Subdivision.Slice.Rational.Record.code_count
  IntervalSums.Signed.Gram.Parameters.order_eq
  IntervalSums.Signed.Gram.Parameters.mass_spec
  IntervalSums.Signed.Gram.Parameters.local_case
  IntervalSums.Signed.Gram.Parameters.coded_case
  IntervalSums.Signed.Gram.Input.reduction
  IntervalSums.Signed.Gram.Input.coords_eq
  IntervalSums.Signed.Gram.FramePlan.read_states
  IntervalSums.Signed.Gram.FramePlan.offered
  IntervalSums.Anchor.Subdivision.Slice.Rational.Record.rowFintype
  IntervalSums.Signed.Gram.Allowance.compressed
  IntervalSums.Signed.Gram.limits
  IntervalSums.Signed.Gram.Grammar.precision
  IntervalSums.Signed.Gram.Grammar.program_within
  IntervalSums.Anchor.Subdivision.Slice.Rational.Record.proposals_le
  IntervalSums.Signed.Gram.Literal.compressedColumns
  IntervalSums.Signed.Gram.Literal.directColumns
  IntervalSums.Signed.Gram.FramePlan.alphabet
  IntervalSums.Signed.Gram.FramePlan.frame_bound
  IntervalSums.Anchor.Subdivision.Slice.Rational.Record.top_proposals
  IntervalSums.Signed.Gram.Offered.observable
  IntervalSums.Signed.Gram.Grammar.resources_sq
  IntervalSums.Signed.Gram.Input.choices
  IntervalSums.Signed.Gram.Input.prices_oracle
  IntervalSums.Signed.Gram.Grammar.work_bound
  IntervalSums.Signed.Gram.Grammar.step_products
  IntervalSums.TurnRead.Physical.Build.localExtra
  IntervalSums.TurnRead.Physical.Build.codedExtra
  IntervalSums.TurnRead.Physical.Build.localExtraList_complete
  IntervalSums.TurnRead.Physical.Build.codedExtraList_complete
  IntervalSums.Signed.Gram.Raw.proposals_bound
  IntervalSums.Signed.Gram.LayerPlan.proposals_target
  IntervalSums.Signed.Gram.Input.modelTuples
  IntervalSums.TurnRead.Physical.Build.Closed.codedExtraAlphabet
  IntervalSums.TurnRead.Physical.Build.localInput_eq
  IntervalSums.TurnRead.Physical.Build.codedInput_eq
  IntervalSums.Signed.Gram.Printed.Correct.joint
  IntervalSums.Signed.Gram.Candidates.direct_bound
  IntervalSums.Signed.Gram.Candidates.compressed_bound
  IntervalSums.Signed.Gram.Candidates.local_order
  IntervalSums.Signed.Gram.Candidates.coded_order
  IntervalSums.Upper.ShortHeader.normalized_decode
  IntervalSums.Upper.ShortHeader.recover_decode
  IntervalSums.Upper.ShortHeader.separated_iff
  IntervalSums.Upper.Uniform.Script.check_iff
  IntervalSums.Signed.Gram.Grammar.picked_scores
  IntervalSums.Signed.Gram.transfer_inside
  IntervalSums.TurnRead.Physical.Build.Projective.letter_avg
  IntervalSums.TurnRead.Physical.Build.Enlarged.assignment_witness
  IntervalSums.TurnRead.Physical.Build.projected_checked
  IntervalSums.Upper.NamedKey.ExpandedPositions.address_position
  IntervalSums.RankData.Adjacent.machine_value
  IntervalSums.Signed.Gram.PairRead.testAt_states
  IntervalSums.Signed.Gram.PairRead.grid_value
  IntervalSums.Signed.Gram.PairRead.down_value
  IntervalSums.Signed.Gram.Rising.read_value
  IntervalSums.TurnRead.Physical.Build.counts_round
  IntervalSums.TurnRead.Physical.Build.projection_eq
  IntervalSums.TurnRead.Physical.Build.Counts.byKey
  IntervalSums.Signed.Gram.FramePlan.omitted_value
  IntervalSums.Upper.NamedKey.ExpandedPositions.Placement.at_source_iff
  IntervalSums.Signed.Gram.FramePlan.covers
  IntervalSums.Signed.Gram.Rising.read_bits
  IntervalSums.TurnRead.Physical.Build.Closed.legal_linked
  IntervalSums.TurnRead.Physical.Build.Enlarged.tally
  IntervalSums.TurnRead.Physical.Build.Closed.Position.single_states
  IntervalSums.TurnRead.Physical.Build.Closed.Position.localGate_fit
  IntervalSums.TurnRead.Physical.Build.Closed.Position.codedGate_fit
  IntervalSums.TurnRead.Physical.Build.Closed.fullGate_value
  IntervalSums.TurnRead.Physical.Build.Closed.compressedGate_value
  IntervalSums.Signed.Gram.Input.digits_pos
  IntervalSums.TurnRead.Physical.Build.local_round
  IntervalSums.TurnRead.Physical.Build.coded_round
  IntervalSums.TurnRead.Physical.Build.Enlarged.local_decoding
  IntervalSums.TurnRead.Physical.Build.Enlarged.coded_decoding
  IntervalSums.Signed.Gram.Candidates.degree_spec
  IntervalSums.Signed.Gram.Grammar.emit_bounded
  IntervalSums.Signed.Gram.Grammar.emit_correct
  IntervalSums.TurnRead.Physical.Build.Closed.forward
  IntervalSums.TurnRead.Physical.Build.Closed.local_work
  IntervalSums.TurnRead.Physical.Build.Closed.coded_work
  IntervalSums.TurnRead.Physical.Build.Closed.ordinary_records
  IntervalSums.TurnRead.Physical.Build.Closed.compressed_records
  IntervalSums.TurnRead.Physical.Build.Closed.ordinary_second
  IntervalSums.TurnRead.Physical.Build.Closed.compressed_second
  IntervalSums.TurnRead.Physical.Build.Closed.full_counts
  IntervalSums.TurnRead.Physical.Build.Closed.compressed_counts
  IntervalSums.TurnRead.Physical.Build.Closed.local_result
  IntervalSums.TurnRead.Physical.Build.Closed.coded_result
  IntervalSums.TurnRead.Physical.Build.Closed.printLP
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_result
  IntervalSums.TurnRead.Physical.Build.Closed.packet_decodes
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_of_packets
  IntervalSums.Flow.System.Feasible.replacement
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.uniform
  IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan.hasWidths_of_splits
  IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan.additive_of_names
  IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan.fresh
  IntervalSums.TurnRead.Physical.Build.Closed.packet_incidence
  IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan.balance_of_roles
  IntervalSums.TurnRead.Physical.Build.Closed.LocalPayment.of_balances
  IntervalSums.TurnRead.Physical.Build.Closed.CodedPayment.of_balances
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.shared_seed
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.joined
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.inherit_key
  IntervalSums.TurnRead.Physical.Build.Admissible.local_nonneg
  IntervalSums.TurnRead.Physical.Build.Admissible.coded_nonneg
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.savedKey_witness
  IntervalSums.TurnRead.Physical.Build.Closed.legal_arm
  IntervalSums.TurnRead.Physical.Build.Closed.common_arm
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.joined_arm
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.saved_arm
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.owns.bit
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.owns.ascend
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.distance_record
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.arm_bit
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.saved_local
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.parent_exists
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.owner_unique
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.LocalKey.switch_iff
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.LocalKey.switch_scales
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.LocalKey.meeting_iff
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.LocalKey.meeting_scales
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.saved_path
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.saved_endpoint
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.saved_widths
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.saved_tally
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.siteName_iff
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.carry_mem
  IntervalSums.TurnRead.Physical.Build.Closed.Tally.verifier_coords
  IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan.verifier_exists
  IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan.reads_of_splits
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.saved_reads
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.same_pick
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.joined_down
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.report_step
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.readMark_path
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.readMark_checked
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.readMark_source
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.observedMark_eq
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.verifier_names
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.additive_marks
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.fresh_marks
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.ordinary_payment
  IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment.compressed_payment
  IntervalSums.TurnRead.Physical.Build.Closed.ordinary_of_scores
  IntervalSums.TurnRead.Physical.Build.Closed.compressed_of_scores
  IntervalSums.TurnRead.Physical.Build.Closed.packet_of_scores
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_of_scores
  IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.VerifierTree.truthful_ranks
  IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.VerifierTree.sampled_rank_value
  IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.VerifierTree.sampled_coded
  IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.true_score_avg
  IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.coded_score_avg
  IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.packet_score_bound
  IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.estimate
  IntervalSums.TurnRead.Physical.Build.Closed.ordinary_packets
  IntervalSums.TurnRead.Physical.Build.Closed.compressed_packets
  IntervalSums.TurnRead.Physical.Build.Closed.packet_bound
  IntervalSums.Signed.Gram.ReaderCost.fetch_eq
  IntervalSums.Signed.Gram.ReaderCost.cached_eq
  IntervalSums.Signed.Gram.ReaderCost.run
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_correct
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_formulation
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_time
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_construction
  IntervalSums.Lower.Endpoints.Distinct.transfer
  IntervalSums.Lower.theorem_three
  IntervalSums.Lower.Endpoints.prescribed_distinct
  IntervalSums.JointLP.lower_distinct
  IntervalSums.JointLP.prescribed_lower_distinct
  IntervalSums.Upper.cap_budget
  IntervalSums.TheoremOne.capped_formulation
  IntervalSums.Corollary.capped_endpoints_formulation
  IntervalSums.Signed.Gram.Printed.Correct.capped
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_capped
  IntervalSums.Machine.Multitape.simulate
  IntervalSums.Machine.Frame.simulate_tapes
  IntervalSums.Machine.Lookup.gram_data
  IntervalSums.Machine.Lookup.gram_query
  IntervalSums.Machine.Cache.cached
  IntervalSums.Machine.Arithmetic.computes
  IntervalSums.Machine.Product.computes
  IntervalSums.Machine.Product.read_result
  IntervalSums.Machine.Apply.tapes
  IntervalSums.Machine.Division.computes
  IntervalSums.Machine.DivisionApply.tapes
  IntervalSums.Machine.Gcd.computes
  IntervalSums.Machine.Reduce.computes
  IntervalSums.Machine.RationalSum.computes
  IntervalSums.Machine.Compare.computes
  IntervalSums.Machine.Compare.products
  IntervalSums.Machine.Canonical.fractions
  IntervalSums.Machine.Canonical.computes
  IntervalSums.Machine.Canonical.time_eq
  IntervalSums.Machine.Dot.computes
  IntervalSums.Machine.Dot.time_eq
  IntervalSums.Machine.Multitape.runUntil_iff
  IntervalSums.Machine.Dot.evaluate_eq
  IntervalSums.Machine.Triple.computes
  IntervalSums.Machine.GramDot.cell_tapes
  IntervalSums.Machine.GramDot.cell_from_factors
  IntervalSums.Machine.GramDot.entry_tapes
  IntervalSums.Machine.Batch.time_eq
  IntervalSums.Machine.Batch.tapes
  IntervalSums.Machine.RootSums.computes
  IntervalSums.Machine.RootSums.execute_eq
  IntervalSums.Machine.GramDot.source_length
  IntervalSums.Machine.GramDot.print
  IntervalSums.Machine.Identity.run
  IntervalSums.Machine.Pairs.prints
  IntervalSums.Machine.Assemble.computes
  IntervalSums.Machine.Flatten.tapes
  IntervalSums.Machine.Blocks.columns_nodup
  IntervalSums.Machine.Blocks.columns_complete
  IntervalSums.Machine.Blocks.decode
  IntervalSums.Machine.Blocks.gram
  IntervalSums.Signed.Gram.Prepared.run
  IntervalSums.TurnRead.Physical.Build.Closed.prepareLP_eq
  IntervalSums.TurnRead.Physical.Build.Closed.printLP_tapes
  IntervalSums.Machine.Gather.run
  IntervalSums.Machine.Load.tapes
  IntervalSums.Machine.Keep.exact_steps
  IntervalSums.Machine.Iterate.tapes
  IntervalSums.Machine.Round.computes
  IntervalSums.Machine.Round.time_eq
  IntervalSums.Machine.Script.update
  IntervalSums.Machine.Tensor.update_eq
  IntervalSums.Machine.Schedule.run
  IntervalSums.Machine.Schedule.execute_of_computes
  IntervalSums.Machine.AllGram.initial
  IntervalSums.Machine.AllGram.computes_of_width
  IntervalSums.Machine.AllGram.update_length
  IntervalSums.Machine.AllGram.final_length
  IntervalSums.Machine.AllGram.resources
  IntervalSums.Machine.AllGram.formulation
  IntervalSums.Signed.Gram.Grammar.Work.tapes

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Tests

open IntervalSums

/-- The example in Section 4.3 stores each mark as its position plus one. -/
def exampleBlock : Marks.Block where
  rank i := if i = 0 then 0 else if i ≤ 2 then 1 else if i = 3 then 5 else 7
  lo := 0
  hi := 4
  origin := 0
  width := 8
  nonempty := by decide
  mono := by intros; split_ifs <;> omega
  bounds := by intros; split_ifs <;> omega

example : (List.range 5).map (exampleBlock.mark 4) = [0,3,3,4,5] := by decide
example : (List.range 5).map (exampleBlock.count 4) = [1,1,1,3,4] := by decide

/-- The two children can have negative scores. The missing child of the
other rule makes it infeasible even with a very high local score. -/
def rules : ℕ → ℕ → List (Bellman.Rule ℕ Unit Int)
  | 0, 0 => [.leaf () (-3)]
  | 0, 1 => [.leaf () (-2)]
  | 1, 0 => [.unary () 100 2, .split () 1 0 1]
  | _, _ => []

example : (Bellman.solve [0,1,2] rules 1 0).map Prod.snd = some (-4) := by decide
example : (Bellman.solve [0,1,2] rules 1 2).isNone = true := by decide
example : (Bellman.build [0,1,2] rules 1).2 = 4 := by decide

end Tests

namespace MachineTests
open IntervalSums.Machine IntervalSums.Machine.Arithmetic

def check_until {α : Type} [BEq α] (step : α → Option α) (expected : α) : Nat → α → Bool
  | 0, q => q == expected && (step q).isNone
  | k+1, q =>
    match step q with
    | none => q == expected
    | some q' => check_until step expected k q'
def sample (i j : Nat) : Bool :=
  let check (op : Kind) (r : Nat) :=
    let s := (field i ++ field j).length
    let m := Multitape.compile (machine op)
    let t := match op with
    | .add | .sub _ => 10*s + 18
    | .mul => s*(3*s) + 9*s + 14
    check_until m.step (Multitape.setup (output r)) t (Multitape.setup (input i j))
  check .add (i+j) && check .mul (i*j) && check (.sub false) (i-j) && check (.sub true) (decide (i < j)).toNat
#eval show IO Unit from do
  unless (List.range 32).all fun i => (List.range 32).all fun j => sample i j do
    throw <| IO.userError "Unsigned arithmetic machine failed"
def framedSample (i j : Nat) : Bool :=
  let check (op : Kind) :=
    let s := (field i ++ field j).length
    let m := Multitape.compile (Frame.machine (machine op))
    let t := 4 * time op s + 4
    let saved : Fields.Four Tape := ⟨[true,false], [], [false], [true,true,false]⟩
    let src := Frame.initial (input i j) saved
    let dst := Frame.final (output (Arithmetic.eval op i j)) saved
    check_until m.step (Multitape.setup dst) t (Multitape.setup src)
  check .add && check .mul && check (.sub false) && check (.sub true)
#eval show IO Unit from do
  unless (List.range 8).all fun i => (List.range 8).all fun j => framedSample i j do
    throw <| IO.userError "Framed arithmetic machine failed"

end MachineTests

namespace MachineTests
open IntervalSums.Machine IntervalSums.Machine.Multitape IntervalSums.Machine.SumProgram

/-- Execute tape transitions with a hard cutoff. Check the entire final layout. -/
def matchesLayout {Q : Type} (p : Fields.Control Q) (t : Nat)
    (start : Fields.Config Q) (stop : Fields.Four Tape) : Bool :=
  match runUntil p t (setup start) with
  | none => false
  | some (_, (_, s)) => s == layout stop

def divGcd (a b : Nat) : Bool :=
  let x := field a ++ field b
  let xs := [true,false,false]
  let ys := [false,true]
  matchesLayout Division.machine (Division.time x.length) (Division.input a b)
      (Division.output (a/b) (a%b)).2 &&
    matchesLayout Gcd.machine (Gcd.time x.length) (Gcd.clean Gcd.start (x ++ xs) ys)
      (streams xs (field (Nat.gcd a b) ++ ys))

def fractions (s t : Bool) (a b c d : Nat) : Bool :=
  let xs := [false,true,true]
  let ys := [true,false]
  let u := Product.operand s a b
  let v := Product.operand t c d
  let x := RationalSum.fraction s a b
  let y := RationalSum.fraction t c d
  let src := streams (u ++ v ++ xs) ys
  let l := (u ++ v).length
  let check (op : Canonical.Kind) (z : Rat) :=
    let p := Canonical.program op
    matchesLayout p.machine (Canonical.time op l) (p.start, src)
      (streams xs (ratField z ++ ys))
  matchesLayout Compare.machine (Compare.time l) (.start, src)
      (streams xs (field (decide (x < y)).toNat ++ ys)) &&
    check .add (x+y) && check .mul (x*y)

def dotCases : List (List Dot.Pair × Rat) :=
  [([],0), ([(1/2,1/3)],1/6), ([(2/3,-3/5),(-1/2,-4/5)],0),
    ([(0,1),(3/7,7/3),(-1/2,1/3)],5/6),
    ([(-2/5,3/7),(1/2,3/4),(1/7,-1/2),(2/3,-1/4)],-29/840)]

def tripleCase : Bool :=
  let ts : List Triple.Term := [(1/3, 3/7, 7/5), (-1/2, 1/5, 1)]
  let src := Triple.input ts
  matchesLayout Triple.machine (Triple.time src.length)
    (Triple.initial src []) (streams [] (ratField (1/10)))

/-- Both routes must yield the same bytes. This example includes a zero,
opposite signs and an asymmetric entry to detect transposition. -/
def blocks : Bool :=
  let jobs : RootSums.ArrayOfPairs := [[(1,2)],[(1/2,-1)],[],[(1/3,1/2),(1/3,1)]]
  let rows : List (List Rat) := [[2,-1/2],[0,1/2]]
  let src := Lookup.encoded rows
  let target := unary 2 ++ Lookup.cells [1,0,0,1] ++
    Lookup.cells [2,-2,-1/2,1/2,0,0,1/2,-1/2]
  matchesLayout Blocks.program.machine (20*src.length+2) (Blocks.program.start, streams src [])
    (streams target []) && RootSums.execute (RootSums.input 2 jobs) == some target &&
    RootSums.execute (RootSums.input 0 []) == some (unary 0)

#eval show IO Unit from do
  for (a,b) in [(0,0),(0,5),(12,0),(1,11),(10,5),(30,18),(144,89),(195,45)] do
    unless divGcd a b do throw <| IO.userError s!"Division or gcd failed at {a}, {b}"
  for (s,t,a,b,c,d) in [(false,true,1,2,3,6),(true,true,1,2,3,6),
      (false,true,2,3,3,5),(true,false,0,2,3,7),(true,false,2,6,2,4),
      (true,true,3,6,2,4),(true,false,0,2,0,7),(false,false,21,3,8,2)] do
    unless fractions s t a b c d do throw <| IO.userError "Signed arithmetic failed"
  for (ps,ans) in dotCases do
    unless Dot.evaluate ps == some ans do throw <| IO.userError "Dot product failed"
  unless Dot.executeWith 53 (Dot.input []) == none &&
      Dot.executeWith 54 (Dot.input []) == some (ratField 0) do
    throw <| IO.userError "Wrong transition count for an empty dot product"
  unless tripleCase do throw <| IO.userError "Split term failed"
  unless blocks do throw <| IO.userError "Wrong coefficient tape"

end MachineTests

namespace MachineTests
open IntervalSums IntervalSums.Machine

/-- Two rounds of x ↦ 1 + x²/2 starting at zero. The same field is
fetched twice per split. Its final value 3/2 receives weight 2/3. -/
def recurrence : Bool :=
  let order : Enumerate.Input Unit := ⟨[()], by simp, by simp⟩
  let jobs : Unit → List (Tensor.Job Unit) :=
    fun _ => [(1, none, none), (1/2, some (), some ())]
  let finalCode : Script.Code Unit :=
    Script.emit (unary 1 ++ unary 1 ++ ratField (2/3)) ++ [Sum.inr ()]
  let src := Schedule.input order (Schedule.step order jobs) finalCode 2 (ratField 0)
  let target := unary 1 ++ Lookup.cells [1,1,-1]
  matchesLayout Schedule.program.machine 5000000
    (Schedule.program.start, SumProgram.streams src []) (SumProgram.streams target [])

#eval show IO Unit from do
  unless recurrence do throw <| IO.userError "Two rounds and coefficient output failed"

end MachineTests

namespace MachineTests.OneLeaf
open IntervalSums IntervalSums.Machine
open Flow.TreeGram

def grammar : Flow.System Unit Unit where
  src _ := ()
  kids _ := .leaf
  root _ := True
  height _ := 0
  down _ _ h := False.elim h

local instance : DecidablePred grammar.root := fun _ => isTrue trivial

abbrev Key := Signed.Fields Empty Unit
def keys : List Key := [none, some (.inr ())]
def automaton (i : Key) : Automaton Unit Unit where
  leaf _ _ := if i.isSome then -2/3 else 1
  unary _ _ _ := 0
  split _ _ _ _ := 0
  final _ := 1

def single : Enumerate.Input Unit := ⟨[()], by simp, by simp⟩
def pair : Enumerate.Input (Unit × Unit) := ⟨[((),())], by simp, by simp⟩
abbrev Q (_ : Key) := Unit
def index : Enumerate.Input (AllGram.Index Unit Q) where
  data := keys.flatMap fun i => keys.map fun j => ⟨i,j,(),(),()⟩
  nodup := by decide
  complete x := by
    obtain ⟨i,j,⟨⟩,⟨⟩,⟨⟩⟩ := x
    have he (v : Key) : v ∈ keys := by
      rcases v with _|(_|u) <;> first | contradiction | simp [keys]
    exact List.mem_flatMap.mpr ⟨i, he i, List.mem_map.mpr ⟨j, he j, rfl⟩⟩

def src := AllGram.input grammar (Q := Q) automaton single single (fun _ _ => pair) keys index

/-- The two records have values 1 and -2/3 on the only tree. -/
def expected := unary 2 ++ Lookup.cells [1,0,0,1] ++
    Lookup.cells [1,-1,-2/3,2/3,-2/3,2/3,4/9,-4/9]

#eval show IO Unit from do
  unless Schedule.execute 10000000 src == some expected do
    throw <| IO.userError "One-leaf Gram formulation failed"

end MachineTests.OneLeaf

namespace CounterTests

open IntervalSums.CutCounters

-- The two endpoint cuts agree even when the middle of the row saturates.
example : rowFailures 2 (fun j => j) (fun j => min 2 (j-1))
    (fun j => min 2 (5-j)) 1 5 = 0 := by decide

-- A missed hit at the very last update and a wrong terminal value each cost one.
example : rowFailures 2 (fun j => j) (fun _ => 0) (fun j => 4-j) 3 4 = 1 := by decide
example : rowFailures 2 (fun j => j) (fun j => j-3) (fun _ => 2) 3 4 = 1 := by decide

-- A stride counts events globally, including a partial block before the row.
example : count 3 (prefixCount (hits 2 (fun _ => true))) 1 4 = 2 := by decide
example : rowFailures 1 (fun j => j) (fun _ => 0) (fun _ => 0) 4 4 = 0 := by decide

end CounterTests

namespace CounterTests
open IntervalSums CutCounters

-- Section 2.7. Both proposals have largest count error one. The second
-- gives the right answer more often, yet it fails four update tests.
private def actual (j : ℕ) := [0,1,1,1,2,2,3].getD j 0
example : failures 3 actual (fun j => [0,1,2,2,3,3,3].getD j 0) 6 = 1 := by decide
example : failures 3 actual (fun j => [0,1,2,1,3,2,3].getD j 0) 6 = 4 := by decide

-- A missing event differs from a present event whose rounded mass is zero.
example : CutCode.test 0 none = false := by decide
example : CutCode.test 0 (some 0) = true := by decide
example : CutCode.recover 4 0 0 (CutCode.row 8 4 0 0 (some 0)) = some 0 := by decide
example : CutCode.recover 4 0 0 (CutCode.row 8 4 0 0 none) = none := by decide
example : CutCode.recover 4 0 9 (CutCode.row 8 4 0 9 (some 9)) = some 12 := by decide
example : CutCode.recover 4 1 4 (CutCode.row 8 4 1 4 (some 4)) = some 4 := by decide

end CounterTests

namespace FrameworkTests
open IntervalSums CutGraph

-- A bad prefix proposal can expose a negative index. The endpoint must
-- remain signed, even when both adjacent updates pass.
example : CutStable.Exposes 5 0 2 0 (-1) := by unfold CutStable.Exposes; decide
example : CutStable.link 5 1 2 1 3 0 = 0 := by decide
example : CutStable.link 2 1 2 2 2 2 = 0 := by decide
example : CutLocal.localTests 4 4 5 4 0 1 0 0 1 2 = 2 := by decide
example : CutRelative.later 5 3 = 31 := by decide
example : CutRelative.lastCut 5 2 3 = 124 := by decide
example : CutUniform.bits 0 0 1 = 2 := by decide
example : CutUniform.bits 8 3 2 = 64 := by decide

private def pick (edges : List Bool) (allow : Fin 1 → Bool → Bool)
    (w : Bool → ℤ) :=
  (Longest.run (fun _ => ()) (fun _ => ()) edges allow (fun _ => w)).map (fun p => p 0)

example : pick [false,true] (fun _ _ => true) (fun a => if a then -3 else -7) =
    some true := by decide
example : pick [false,true] (fun _ _ => true) (fun _ => -7) = some false := by decide
example : pick [false,true] (fun _ _ => false) (fun _ => 1) = none := by decide

-- Both physical edges have negative rational rewards. The positive
-- increment fails both updates at unit price, giving -1/2 - 2 = -5/2.
-- The other physical edge is listed first and wins a tie.
example : CutStable.link 1 1 0 0 0 0 = 2 := by decide
example : CutLocal.localTests 0 1 1 1 0 1 0 0 0 0 = 2 := by decide
private def input (r : ℚ) : Rational.Input Bool Unit Unit Unit 1 where
  query _ := ()
  cut _ := 1
  a _ := 0
  b _ := 1
  lev _ _ := 0
  resolution := 1
  scale _ _ := 1
  w _ := 1
  orig j g := if j = 0 then 0 else if g then -1/2 else r
  score _ _ _ := 0

private def chosen (r : ℚ) :=
  (Rational.run (input r) (fun _ => ()) (fun _ => ()) (fun _ g _ => g.toNat)
    1 0 [()] [false,true] (fun j g => j != 0 || !g)
    (fun _ _ => [(fun _ => 0,fun _ => 0)])).map (fun x => (x 1).1)

#eval show IO Unit from do
  unless chosen (-3) == some true && chosen (-5/2) == some false && chosen (-2) == some false do
    throw <| IO.userError "Rational path comparison failed"

end FrameworkTests

namespace ConstructionTests
open IntervalSums

-- These cases include an empty price vector, a power of two and an
-- unbounded scale truncated at the number of available slots.
#eval show IO Unit from do
  unless CutDyadic.copies (fun _ : Unit => 0) () == 1 &&
      CutDyadic.resolution (1/2) == 4 &&
      CutDyadic.level 5 1024 == 3 &&
      CutDyadic.precision 1 1 24 == 1 do
    throw <| IO.userError "Rational dyadic parameters failed"

private def small : CutPaths.Tables Unit Unit :=
  CutConstruct.generate id 2 0 0 (fun _ => 0) (fun _ => 2)
    (fun _ _ => 0) (fun _ => 0) 24

-- One level, one ordinal and a short precision field. Each of the
-- 1024 candidates must respect the endpoint and cap restrictions.
#eval show IO Unit from do
  let a := small () 0
  let b := small () 1
  let c := small () 2
  unless a.length == 1024 && b.length == 1024 && c.length == 1024 &&
      a.all (fun z => z.1 () == 0) && c.all (fun z => z.2 () == 0) &&
      b.all (fun z => z.1 () ≤ 1 && z.2 () ≤ 1) &&
      b.any (fun z => z.1 () == 1 && z.2 () == 1) do
    throw <| IO.userError "Generated table mismatch"

end ConstructionTests

namespace TapeListTests
open IntervalSums.Machine Multitape SumProgram

private def runBits (p : Prog) (fuel : Nat) (x : Tape) :=
  (runUntil p.machine fuel (setup (p.start, streams x []))).map fun r =>
    (r.1, outputBits r.2.2.src, outputBits r.2.2.dst)

#eval show IO Unit from do
  for n in [0,1,3,5] do
    let t := Words.time n
    unless runBits Words.program t (unary n) == some (t, [], Words.output n) &&
        runBits Words.program (t-1) (unary n) == none do
      throw <| IO.userError "Incorrect candidate stream or tape count"
  for l in [[], [[]], [[true,false], [], [true]]] do
    let bits := rows l
    unless runBits Tally.program (2*bits.length) bits == some (2*bits.length, [], ticks l.length) do
      throw <| IO.userError "Incorrect record count"

end TapeListTests

namespace TapePathTests
open IntervalSums IntervalSums.Machine Multitape SumProgram

private def order : Enumerate.Input Bool :=
  ⟨[false,true], by decide, fun b => by cases b <;> decide⟩

private def exampleInput (possible : Bool) :=
  Path.Solve.input id id order (fun j : Fin 2 => fun e => possible || e == (j.val == 0))
    (fun j e => if e then (-3/5 : Rat) else if j.val == 0 then -1/5 else -2)

private def exampleRun (possible : Bool) :=
  let p := Path.Solve.machine
  (runUntil p.machine 5000000 (setup (p.start, streams (exampleInput possible) []))).map fun r =>
    (r.1, outputBits r.2.2.src, outputBits r.2.2.dst)

-- In the first graph the two layers force incompatible edges. In the
-- second graph a greedy first choice would give a worse total reward.
#eval show IO Unit from do
  unless (exampleRun false).map Prod.snd == some ([], [false]) &&
      (exampleRun true).map Prod.snd == some ([], true :: (field 1 ++ field 1)) do
    throw <| IO.userError "Signed path tape output failed"

end TapePathTests

namespace EndpointTests
open IntervalSums.Machine.GramLP.Endpoint

-- With two anchors the order is two. At Q = 4 it just qualifies for
-- the direct construction. The order for the full length jumps at 29.
example : change .infty 28 2 4 = false := by decide +kernel
example : change .infty 29 2 4 = true := by decide +kernel
example : change .infty 29 2 3 = false := by decide +kernel
example : change .one 29 2 4 = false := by decide +kernel

end EndpointTests

-- Adaptive cuts, shared boundary error, child updates and four-tape costs.
#check_exports
  IntervalSums.Adaptive.Reach.reports
  IntervalSums.Adaptive.inherit_both
  IntervalSums.Adaptive.Batch.coupled
  IntervalSums.Adaptive.View.guarantee
  IntervalSums.Adaptive.View.open_pt
  IntervalSums.Adaptive.Batch.send_pt
  IntervalSums.Adaptive.tapes
  IntervalSums.AdaptiveScale.ofView
  IntervalSums.AdaptiveScale.Carry.counts_read
  IntervalSums.AdaptiveScale.Carry.counts_length
  IntervalSums.AdaptiveScale.Carry.Request.correct
  IntervalSums.AdaptiveScale.Carry.Transfer.rise
  IntervalSums.AdaptiveScale.Carry.Pivot.correct
  IntervalSums.AdaptiveScale.Carry.tapes
  IntervalSums.AdaptiveScale.Sweep.children
  IntervalSums.AdaptiveScale.Sweep.inherited
  IntervalSums.AdaptiveScale.Branch.sweep
  IntervalSums.AdaptiveScale.Midpoint.error
  IntervalSums.AdaptiveScale.Midpoint.Input.tapes

-- Capacity lift and sparse construction.
#check_exports
  IntervalSums.Adaptive.Cap.Layout.sound
  IntervalSums.Adaptive.Cap.Layout.complete
  IntervalSums.Adaptive.Cap.Layout.capacity_lift
  IntervalSums.Adaptive.Cap.capacity_tapes
  IntervalSums.Adaptive.Cap.Book.product_pt

-- Both directions of the incidence matrix and service at the original capacities.
#check_exports
  IntervalSums.AdaptiveScale.Sweep.example_gap
  IntervalSums.MixedService.Input.both
  IntervalSums.MixedService.Input.penalties
  IntervalSums.MixedService.Input.real_formulation
  IntervalSums.MixedService.Input.original
  IntervalSums.MixedService.Input.thin_hull
  IntervalSums.MixedService.Input.thin_objective
  IntervalSums.MixedService.Input.service_formulation
  IntervalSums.MixedService.Input.service_best
  IntervalSums.MixedPivot.states_le
  IntervalSums.MixedPivot.rules_le
  IntervalSums.MixedPivot.steps_le
  IntervalSums.MixedPivot.Case.printed
  IntervalSums.MixedPivot.Case.formulation
  IntervalSums.MixedPivot.Case.original
  IntervalSums.MixedPivot.Case.form_pt
  IntervalSums.MixedPivot.Case.solve_pt
  IntervalSums.MixedPivot.Case.with_coordinates
  IntervalSums.MixedPivot.Case.packet_columns
  IntervalSums.MixedPivot.Case.polytope_eq
  IntervalSums.ServiceDP.Task.correct
  IntervalSums.ServiceDP.Task.at_rate
  IntervalSums.ServiceDP.short_trees
  IntervalSums.ReportRaw.Raw.good
  IntervalSums.ReportRaw.Raw.bits_eq
  IntervalSums.ReportRaw.Raw.report_eq
  IntervalSums.ReportRaw.Raw.charge_eq
  IntervalSums.ReportRaw.Raw.usable_iff
  IntervalSums.ReportRaw.graph_pt
  IntervalSums.ReportRaw.scores_pt
  IntervalSums.ReportRaw.Raw.formulation
  IntervalSums.ReportRaw.Raw.penalties
  IntervalSums.ReportRaw.Raw.solution
  IntervalSums.ReportRaw.Raw.original
  IntervalSums.ReportRaw.Raw.powerQ_pt
  IntervalSums.ReportRaw.Raw.admissible
  IntervalSums.ReportRaw.Raw.selectedQ_le
  IntervalSums.ReportRaw.Raw.rows
  IntervalSums.ReportRaw.Raw.rows_one
  IntervalSums.ReportRaw.Raw.rate
  IntervalSums.ReportRaw.Raw.rate_one
  IntervalSums.ReportRaw.Raw.source_length
  IntervalSums.ReportRaw.Raw.lp_length
  IntervalSums.ReportRaw.lpController
  IntervalSums.ReportRaw.scalarController
  IntervalSums.ReportRaw.lp_tapes
  IntervalSums.ReportRaw.objective_tapes
  IntervalSums.ReportRaw.service_tapes

namespace AdaptiveTests
open IntervalSums.Adaptive

-- Multiplicities are binary. Both children see the same decision.
example :
    let J : Cell := ⟨1,8⟩
    let w := View.zero.openAt J J 3
    let k := 2^80 + 37
    let b := w.send J 1 3 3 ⟨2,8⟩ k
    b.b = k ∧ b.r.pre = k ∧ b.l.suf = k := by decide +kernel

-- A token reduced to the pivot counts there and disappears from both sides.
example :
    let J : Cell := ⟨1,8⟩
    let w := View.zero.openAt J J 3
    let b := w.send J 1 3 3 ⟨3,3⟩ 7
    b.b = 7 ∧ b.r = .zero ∧ b.l = .zero := by decide +kernel

-- The gap [4,6] in Section 2.3. The second decision updates both
-- the suffix seen in the gap and the prefix seen at position eight.
example :
    let J : Cell := ⟨1,8⟩
    let a := (View.zero.openAt J J 3).send J 1 3 3 ⟨2,5⟩ 1
    let b := a.send J 1 3 3 ⟨1,8⟩ 1
    let c := (b.r.openAt J ⟨4,8⟩ 7).send J 1 3 7 ⟨5,8⟩ 2
    [4,5,6].map (c.l.read J true false) = [1,1,0] ∧
    [4,5,6].map (c.l.read J true true) = [2,2,2] ∧
    [4,5,6].map (c.l.read J false false) = [0,1,2] ∧
    [4,5,6].map (c.l.read J false true) = [0,2,2] ∧
    c.b = 4 ∧ c.r.read J true true 8 = 4 := by decide +kernel

end AdaptiveTests
