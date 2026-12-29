/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPStage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Computing the scalar formulation request from the printed network -/

namespace IntervalSums.Machine.JointLP
open Words Path.Counter CutPaths VectorLP

variable {ι : Type} {R n B : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Extra (V i) (G i) (S i) (J i) (Z i) (n i))
    (T : (i : ι) → Tables (C i) (I i)) (ω : (i : ι) → I i → Rat) (δ : ι → Rat)

theorem vertices (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => field (B i)))
    (ht : Bound R (fun i => VectorLP.states (p i) (B i)))
    (ha : PT R x (fun i => (a i).extra (p i))) :
    PT R x (fun i => table ((a i).request (p i) (B i) (T i) (ω i) (δ i)).sk
      ((a i).vertices (p i) (B i)).data) := by
  have hc : Bound R (fun i => Path.Counter.count (p i).u (B i) (p i).cs.data.length) :=
    ht.mono (fun i => by rw [(Signed.ordered (p i).cs).length]; exact le_rfl)
  have hp : Bound R (fun i => ((p i).u+1)*2^B i) := by
    refine ht.mono (fun i => Nat.le_self_pow (Fintype.card_pos (α := C i)).ne' _)
  have he : Bound R (fun i => 2^B i) :=
    hp.mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hz : Bound R (fun i => (p i).u) := hp.mono fun _ =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hb := hw.ticksNat (he.mono (fun _ => Nat.lt_two_pow_self.le))
  have hn := (upto_pt h).ticksNat hz
  unfold data Signed.graph at h
  have hs := states_pt (cs := fun i => (p i).cs) hn (hb.powTwo.ticksNat he) h.left.left.size hc
  unfold Extra.extra Joint.Aux.extra at ha
  exact product_pt ha.right.right.left hs

theorem requestPT (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => field (B i)))
    (ht : Bound R (fun i => VectorLP.states (p i) (B i)))
    (ha : PT R x (fun i => (a i).extra (p i)))
    (hp : PT R x (fun i => (program (p i) (B i) (T i) (ω i) (δ i)).encode)) :
    PT R x (fun i => ((a i).request (p i) (B i) (T i) (ω i) (δ i)).input) := by
  let q := fun i => (a i).request (p i) (B i) (T i) (ω i) (δ i)
  let ls := fun i => List.finRange (n i+1)
  let ix := fun z : StepIndex ls => z.1
  let g := fun i => (program (p i) (B i) (T i) (ω i) (δ i)).graph
  let b := fun z : StepIndex ls => guardStage
    ((g (ix z)).plan.stage (record ls z)) (δ (ix z))
  have vs := vertices p a T ω δ h hw ht ha
  unfold Sparse.encode at hp
  have as := names hp.right.left
  have ends : PT R x (fun i => (q i).base.ends) := by
    have hh := vs.tabulate (fun i s => Frame.encode ((q i).sk s) [ScalePT.bit True])
      (vs.localInput.left.pair (PT.const vs.localInput.input _))
    exact hh.pair hh
  have st := stages hp.right.left hp.left
  have tr : PT R x (fun i => (q i).base.transitions) := by
    have z := st.localInput
    have body := Joint.layer (b := b) (l := fun j => (q (ix j)).ss.data)
      (f := fun j => (q (ix j)).P.transition (record ls j))
      z.left (z.right.comp (vs.pull ix)) (by
        intro j s e t
        change (((_ && decide (_ → _)) = true ∧ _ ∧ _) ↔
          (((_ ∧ _) ∧ (_ → True) ∧ (_ → True)) ∧ _ ∧ _))
        simp only [Bool.and_eq_true,decide_eq_true_iff,implies_true,and_true]
        exact Iff.rfl)
    exact st.tabulate _ body
  unfold Extra.extra Joint.Aux.extra Joint.Aux.contributions at ha
  have wt : PT R x (fun i => (q i).base.amounts) := by
    have both := st.zipTables ha.right.right.right.right.left
    have z := both.localInput.left
    have body := Joint.amounts (b := b) (aa := fun j => (p (ix j)).gs)
      (key := fun j => (p (ix j)).edge) (project := fun _ => Prod.fst)
      (w := fun j => (a (ix j)).d.contribution (record ls j))
      (text := fun j e => Frame.encode (stateName (p (ix j)).cs.data e.2.1)
        (stateName (p (ix j)).cs.data e.2.2))
      z.left z.right (fun j => (p (ix j)).edge_inj) (fun _ _ => rfl)
    exact both.tabulate _ body
  have hn := st.size.eq (z := fun i => ticks (n i+1)) (by intro i; rw [List.length_finRange])
  exact ha.left.pair (ha.right.left.pair (hn.countNat.pair (ha.right.right.right.left.pair
    ((vs.pair (as.pair (ends.pair tr))).pair (wt.pair ha.right.right.right.right.right)))))

end IntervalSums.Machine.JointLP
