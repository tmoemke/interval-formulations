/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldFees

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Joining disjoint column families -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open TurnRead.Physical.Build.Closed

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

omit [∀ i, DecidableEq (Z i)] in
theorem Auxiliary.sum {B C : ι → Type} {L : (i : ι) → B i → Test (p i).Tuple}
    {U : (i : ι) → C i → Test (p i).Tuple}
    (hl : Auxiliary R x p L) (hu : Auxiliary R x p U) :
    Auxiliary R x p (fun i => Sum.elim (L i) (U i)) := by
  obtain ⟨ls,lk,li,lt,lh⟩ := hl
  obtain ⟨us,uk,ui,ut,uh⟩ := hu
  have g := sumRows lt ut
  refine ⟨_,_,fun i => sum_inj (li i) (ui i),g,Family.intro g ?_⟩
  intro κ ix y j hy hj
  apply Ready.bySum hj
  · intro κ' f a eq ha
    simp only [eq,Sum.elim_inl]
    exact lh.atKey (ix ∘ f) a (hy.pull f) ha
  · intro κ' f a eq ha
    simp only [eq,Sum.elim_inr]
    exact uh.atKey (ix ∘ f) a (hy.pull f) ha

omit [∀ i, DecidableEq (Z i)] in
theorem Auxiliary.join {B C : ι → Type} {u : (i : ι) → B i ⊕ C i → Test (p i).Tuple}
    (hl : Auxiliary R x p (fun i j => u i (.inl j)))
    (hr : Auxiliary R x p (fun i j => u i (.inr j))) : Auxiliary R x p u := by
  have h := hl.sum hr
  have hh : (fun i => Sum.elim (fun j => u i (.inl j)) (fun j => u i (.inr j))) = u := by
    funext i j
    cases j <;> rfl
  rw [hh] at h
  exact h

end
end IntervalSums.Machine.GramLP
