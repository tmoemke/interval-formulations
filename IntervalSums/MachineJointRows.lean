/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointStage
public import IntervalSums.MachineScaleIncome

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating every row of the scalar instance

The source vertices, edge list and counter states are generated once.
For each layer one stage table supplies both transition bits and costs.
-/

namespace IntervalSums.Machine.Joint
open Words Path.Counter

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Aux (V i) (G i) (S i) (J i) (Z i) (n i))

theorem vertices (h : PT R x (fun i => (p i).input))
    (ht : Bound R (Signed.states p)) (ha : PT R x (fun i => (a i).extra (p i))) :
    PT R x (fun i => table ((a i).request (p i)).sk ((a i).request (p i)).ss.data) := by
  have hc := Signed.count_le p ht
  have hp : Bound R (fun i => ((p i).u+1)*2^(p i).B) := by
    refine hc.mono (fun i => ?_)
    have hl : 1 ≤ (p i).cs.data.length := by
      rw [show (p i).cs.data.length = Fintype.card (C i) from (p i).cs.read.length]
      exact Fintype.card_pos
    exact Nat.le_self_pow (by omega) _
  have he : Bound R (fun i => 2^(p i).B) :=
    hp.mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hz : Bound R (fun i => (p i).u) := hp.mono fun _ =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hb := (Signed.bits p h).ticksNat (he.mono (fun _ => Nat.lt_two_pow_self.le))
  have hn := (Signed.slots p h).ticksNat hz
  have hcs := Signed.layout_pt p h
  unfold Layout.input Layout.coords at hcs
  have hs := states_pt (cs := fun i => (p i).cs) hn (hb.powTwo.ticksNat he) hcs.left.size hc
  unfold Aux.extra at ha
  exact product_pt ha.left hs

theorem letters (h : PT R x (fun i => (p i).input))
    (ht : Bound R (Signed.states p)) :
    PT R x (fun i => (p i).layout.edges) := by
  have hg := base_edges (fun i => (p i).layout) (Signed.layout_pt p h)
  have hc := Signed.layout_pt p h
  unfold Layout.input Layout.coords at hc
  exact edges_from_bits (cs := fun i => (p i).cs) (gs := fun i => (p i).gs)
    (Signed.slots p h) (Signed.bits p h) hc.left.size (Signed.count_le p ht) hg

theorem stages (he : Signed.evaluator p) (h : PT R x (fun i => (p i).input))
    (ht : Bound R (Signed.states p)) :
    PT R x (fun i => table (fun j => ((p i).layout.plan.stage j).input)
      (List.finRange (n i+1))) := by
  let L := fun i => (p i).layout
  let ls := fun i => List.finRange (n i+1)
  let ix := fun z : StepIndex ls => z.1
  have hg := Signed.layout_pt p h
  have hj := range_fin_pt ticks (Lists.range_pt (num_pt L hg))
  have z := hj.localInput
  have ha := letters p h ht
  have v := z.right.comp (h.pull ix)

  exact hj.tabulate _ (stage_pt (fun j => L (ix j)) (z.right.comp (hg.pull ix))
    (z.right.comp (ha.pull ix)) (Signed.rewards (fun j => p (ix j)) (Reward.reindex he ix) v (ht.pull ix)) (j := record ls) z.left)

theorem requestPT (he : Signed.evaluator p) (h : PT R x (fun i => (p i).input))
    (ht : Bound R (Signed.states p)) (ha : PT R x (fun i => (a i).extra (p i))) :
    PT R x (fun i => ((a i).request (p i)).input) := by
  let q := fun i => (a i).request (p i)
  let ls := fun i => List.finRange (n i+1)
  let ix := fun z : StepIndex ls => z.1
  let b := fun z : StepIndex ls => (p (ix z)).layout.plan.stage (record ls z)
  have vs := vertices p a h ht ha
  have as := letters p h ht
  have ends : PT R x (fun i => (q i).ends) := by
    have hh := vs.tabulate (fun i s => Frame.encode ((q i).sk s) [ScalePT.bit True])
      (vs.localInput.left.pair (PT.const vs.localInput.input _))
    exact hh.pair hh
  have st := stages p he h ht
  have tr : PT R x (fun i => (q i).transitions) := by
    have z := st.localInput
    have body := layer (b := b) (l := fun j => (q (ix j)).ss.data)
      (f := fun j => (q (ix j)).P.transition (record ls j))
      z.left (z.right.comp (vs.pull ix)) (fun j => (a (ix j)).transition (p (ix j)) _)
    exact st.tabulate _ body
  unfold Aux.extra Aux.contributions at ha
  have wt : PT R x (fun i => (q i).amounts) := by
    have both := st.zipTables ha.right.right.left
    have z := both.localInput.left
    have body := amounts (b := b) (aa := fun j => (p (ix j)).gs)
      (key := fun j => (p (ix j)).edge) (project := fun _ => Prod.fst)
      (w := fun j => (a (ix j)).d.contribution (record ls j))
      (text := fun j e => Frame.encode (stateName (p (ix j)).cs.data e.2.1)
        (stateName (p (ix j)).cs.data e.2.2))
      z.left z.right (fun j => (p (ix j)).edge_inj) (fun _ _ => rfl)
    exact both.tabulate _ body
  have hn := num_pt (fun i => (p i).layout) (Signed.layout_pt p h)
  exact hn.countNat.pair (ha.right.left.pair
    ((vs.pair (as.pair (ends.pair tr))).pair (wt.pair ha.right.right.right)))

end IntervalSums.Machine.Joint
