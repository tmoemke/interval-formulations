/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetBranches

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Choosing the two reader families before printing the LP -/

namespace IntervalSums.Machine.GramLP
open Signed.Gram

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}

theorem splitOutput {b : ι → Bool} (flag : PT R x (fun i => [b i])) (post : ι → Tape → Prop)
    (hf : ∃ out, PT (fun j : {i // b i = false} => R j) (fun j => x j) out ∧
      ∀ j : {i // b i = false}, post j (out j))
    (ht : ∃ out, PT (fun j : {i // b i = true} => R j) (fun j => x j) out ∧
      ∀ j : {i // b i = true}, post j (out j)) :
    ∃ out, PT R x out ∧ ∀ i, post i (out i) := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := ht
  let out := fun i => if h : b i = true then t ⟨i,h⟩ else f ⟨i,by simpa only [Bool.not_eq_true] using h⟩
  refine ⟨out,flag.split (hf.eq ?_) (ht.eq ?_),?_⟩
  · intro j
    simp [out,j.property]
  · intro j
    simp [out,j.property]
  intro i
  unfold out
  split
  · exact ht' ⟨i,by assumption⟩
  · exact hf' ⟨i,by simp_all only [Bool.not_eq_true]⟩

variable {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]

def Readers (R : ι → ℕ) (x : ι → Tape) (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i))
    (hμ : ∀ i j, 0 ≤ (p i).μ j) : Prop :=
  let ix := fun i : {j // (p j).direct = true} => i.val
  let jx := fun i : {j // (p j).direct = false} => i.val
  (Auxiliary (R ∘ ix) (x ∘ ix) (fun i => p (ix i))
      (fun i => (p (ix i)).localM (hμ (ix i))) ∧
    Reported (R ∘ ix) (x ∘ ix) (fun i => p (ix i)) (fun i => (p (ix i)).localY)) ∧
  (Auxiliary (R ∘ jx) (x ∘ jx) (fun i => p (jx i))
      (fun i => (p (jx i)).codedM (hμ (jx i))) ∧
    Reported (R ∘ jx) (x ∘ jx) (fun i => p (jx i)) (fun i => (p (jx i)).codedY))

variable [∀ i, Fintype (A i)] [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (Z i)]
    [∀ i, DecidablePred (p i).P.initial] [∀ i, DecidablePred (p i).P.final]
    [∀ i j s a t, Decidable ((p i).P.transition j s a t)]

theorem matrix_pt (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    {hμ : ∀ i j, 0 ≤ (p i).μ j} (hr : Readers R x p hμ) :
    ∃ out, PT R x out ∧ ∀ i, Carries (p i).aa (p i).zs ((p i).matrix (hμ i)) (out i) := by
  apply splitOutput (b := fun i => (p i).direct) (useLocal h)
  · let ix := fun i : {j // (p j).direct = false} => i.val
    exact assemble_pt (p := fun i => p (ix i)) (h.pull ix) (hu.pull ix) hr.2.1 hr.2.2
      (fun j => (p (ix j)).coded_builds (hμ (ix j)) j.property)
  · let ix := fun i : {j // (p j).direct = true} => i.val
    exact assemble_pt (p := fun i => p (ix i)) (h.pull ix) (hu.pull ix) hr.1.1 hr.1.2
      (fun j => (p (ix j)).local_builds (hμ (ix j)) j.property)

end
end IntervalSums.Machine.GramLP
