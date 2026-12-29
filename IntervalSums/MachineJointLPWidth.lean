/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPSpec
public import IntervalSums.MachineJointLPRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The width and the resulting scalar request in both branches -/

namespace IntervalSums.Machine.JointLP
open Words VectorLP VectorBudget CutPaths Mixed

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 65536

section
variable {V G Y C I D A S J Z : Type} {n : ℕ}
    (a : Extra V G S J Z n) (p : Signed V G Y C I D A n)
    [Fintype I] [Fintype C] [DecidableEq C] [Fintype G]
    [Nonempty I] [Fintype D] [Fintype Y] [Nonempty C]

theorem specification (μ : I → ℚ) (r : Exponent)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) :
    ∃ T ω δ, (program p (bits p r) T ω δ).encode = result p μ r ∧
      a.Good p (bits p r) T ω δ (fun i => (μ i:ℝ)) r := by
  have hm := a.maximum_good p (fun i => (μ i:ℝ)) r
    (fun i => by exact_mod_cast hμ i) (by exact_mod_cast hs)
  rw [bits_eq,result]
  split
  next h => rw [if_pos h]; exact ⟨_,_,_,rfl,hm⟩
  next h =>
    rw [if_neg h]
    have hr : Anchor.AtMost (exponent r) r := by
      cases r with
      | one => exact le_rfl
      | finite x _ => exact Nat.le_ceil x
      | infty => exact False.elim (h rfl)
    by_cases hz : finiteCase p (exponent r)
    · rw [show W p (exponent r) = F p (exponent r) from if_pos hz,selected,if_pos hz]
      exact ⟨_,_,_,rfl,a.average_good p μ _ r (fun i => (hμ i).le) hs
        (Nat.pos_of_ne_zero h) hr⟩
    rw [show W p (exponent r) = U p from if_neg hz,selected,if_neg hz]
    exact ⟨_,_,_,rfl,hm⟩
end

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}

theorem width_pt {q : ι → ℕ} (h : PT R x (fun i => data (p i)))
    (hq : PT R x (fun i => field (q i))) :
    PT R x (fun i => field (W (p i) (q i))) := by
  let b := fun i => decide (finiteCase (p i) (q i))
  have hb : PT R x (fun i => [b i]) :=
    testPT (upto_pt h) (queries h) (dimension h) (epsilon h) hq
  apply hb.split
  · let ix := fun s : {i // b i = false} => s.val
    exact ((uniformPT (upto_pt h) (epsilon h)).pull ix).eq
      (fun s => congrArg field (if_neg (of_decide_eq_false s.property)).symm)
  · let ix := fun s : {i // b i = true} => s.val
    have hu (s : {i // b i = true}) : finiteCase (p s.val) (q s.val) :=
      of_decide_eq_true s.property
    have ht : Bound (R ∘ ix) (q ∘ ix) := ((upto_pt h).tickDigits.count_bound.pull ix).mono
      (fun s => q_le (p s.val).positive (p s.val).atMostOne (hu s))
    have e := (epsilon h).pull ix
    have hd := (e.divRat (b := fun _ => 4) (PT.const e.input _)).powRat ((hq.pull ix).ticksNat ht)
    exact (finitePT ((upto_pt h).pull ix) ((queries h).pull ix) ((dimension h).pull ix) e hd).eq
      (fun s => congrArg field (if_pos (hu s)).symm)

theorem bits_pt {r : ι → Exponent} (h : PT R x (fun i => data (p i)))
    (hq : PT R x (fun i => field (exponent (r i)))) :
    PT R x (fun i => field (bits (p i) (r i))) := by
  let b := fun i => decide (exponent (r i) = 0)
  have hb : PT R x (fun i => [b i]) := by
    apply (hq.same (PT.const h.input (field 0))).eq
    intro i
    simp only [b,List.cons.injEq,and_true]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_iff]; exact
      ⟨fun h => Codec.nat.injective h,fun h => congrArg field h⟩)
  apply hb.split
  · let ix := fun s : {i // b i = false} => s.val
    exact ((width_pt h hq).pull ix).eq
      (fun s => by rw [bits_eq,if_neg (of_decide_eq_false s.property)])
  · let ix := fun s : {i // b i = true} => s.val
    exact ((uniformPT (upto_pt h) (epsilon h)).pull ix).eq
      (fun s => by rw [bits_eq,if_pos (of_decide_eq_true s.property)];rfl)

end IntervalSums.Machine.JointLP
