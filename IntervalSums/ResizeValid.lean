/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StableSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Resizing the padded transcripts of a fixed request

The two walk budgets need not be ordered. The extra slots are skipped
on all pivots, including those outside the retained set. A valid
transcript assigns zero there, so resizing in either direction and
back recovers every answer.
-/
namespace IntervalSums.Comparison.Pivot.Band.CrossBudget
open Finset Batch Anchor.Search Requests Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s a' b' s' : ℕ} {hU : 0 < U} {x : Requests}
    {K : Finset (Fin x.size)}
    (t : Seed U hU) (F : Scale x m a b s) (G : Scale x m a' b' s')
    (hk : K.card ≤ s) (hk' : K.card ≤ s')
    (p : Fin x.size → Rule d) (y : Replies x.size (walks s b) U)

def Valid : Prop := Padding.valid 0 (record (readout t F p K hk) univ y)

theorem valid_iff :
    Valid t F hk p y ↔ ∀ i, readout t F p K hk y i = none → y i = 0 := by
  constructor
  · intro h i hi
    exact h i (y i) (by simp [record,hi])
  intro h i u hu
  simp only [record,mem_univ,if_true,Option.some.injEq,Prod.mk.injEq] at hu
  exact hu.2.symm.trans (h i hu.1)

private theorem outside (i : Fin x.size) (hi : i ∉ x.kept K)
    (r : Fin (walks s b)) (u : Slot (steps U)) :
    readout t F p K hk y ((i,r),u) = none := by
  simp [readout,Budget.Cut.ask,Budget.active,search,selected,hi]

theorem valid_resize (hy : Valid t F hk p y) :
    Valid t G hk' p (resize (walks s' b') y) := by
  rw [valid_iff] at hy ⊢
  rintro ⟨⟨i,r⟩,u⟩ h
  by_cases hr : r.val < walks s b
  · let v : Fin (walks s b) := ⟨r.val,hr⟩
    rw [resize_eq y i r v rfl u]
    apply hy
    by_cases hi : i ∈ x.kept K
    · have hp : Compatible x K K p p (resize (walks s' b') y) y :=
        resize_compatible (fun _ _ => rfl)
      exact (agree t G F hk' hk hp hi hi r v rfl u).symm.trans h
    exact outside t F hk p y i hi v u
  simp only [resize,dif_neg hr]

include G hk' in
theorem resize_back (hy : Valid t F hk p y) :
    resize (walks s b) (resize (walks s' b') y) = y := by
  funext l
  rcases l with ⟨⟨i,r⟩,u⟩
  by_cases hr : r.val < walks s' b'
  · let v : Fin (walks s' b') := ⟨r.val,hr⟩
    rw [resize_eq _ i r v rfl u,resize_eq y i v r rfl u]
  simp only [resize,dif_neg hr]
  symm
  apply (valid_iff t F hk p y).mp hy
  by_cases hi : i ∈ x.kept K
  · exact extra t F G hk hk' p y hi hi r (le_of_not_gt hr) u
  exact outside t F hk p y i hi r u

def validEquiv : {y // Valid t F hk p y} ≃ {z // Valid t G hk' p z} where
  toFun y := ⟨resize (walks s' b') y.val,valid_resize t F G hk hk' p _ y.property⟩
  invFun z := ⟨resize (walks s b) z.val,valid_resize t G F hk' hk p _ z.property⟩
  left_inv y := Subtype.ext (resize_back t F G hk hk' p _ y.property)
  right_inv z := Subtype.ext (resize_back t G F hk' hk p _ z.property)

end
end IntervalSums.Comparison.Pivot.Band.CrossBudget
