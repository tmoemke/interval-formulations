/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBinRecord
public import IntervalSums.SignedSampling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous endpoint probes in a signed table

Any nonnegative test of the estimated bins can be performed jointly
with one column of the original table. The index includes no objective
data. Repeated positions are allowed and the seed is shared.
-/
namespace IntervalSums.Upper.Uniform
open Classical Finset Comparison Signed
noncomputable section

variable {J Ω B C : Type} {d U R : ℕ} {hU : 0 < U}

abbrev Column {U : ℕ} (hU : 0 < U) (R : ℕ) (B C : Type) :=
  Seed U hU × (B → Script U R) × C

def records (hU : 0 < U) (R : ℕ) (y : Ω → B → Number d) (M : Ω → C → ℝ)
    (ω : Ω) (e : Column hU R B C) :=
  if ∀ b, Script.accepts e.1 (e.2.1 b) (y ω b) then M ω e.2.2 else 0

theorem records_nonneg (hU : 0 < U) (R : ℕ) (y : Ω → B → Number d)
    (M : Ω → C → ℝ) (hm : ∀ ω c, 0 ≤ M ω c) (ω : Ω) (e : Column hU R B C) :
    0 ≤ records hU R y M ω e :=
  ite_nonneg (hm _ _) le_rfl

namespace Incidences
variable [Fintype J] (g : Incidences J) (s : Seed U hU)

def padded (R : ℕ) (y : Number d) : Script U R :=
  Record.pad _ (g.script s y)

theorem padded_accepts (hg : g.count ≤ R) (y z : Number d) :
    Script.accepts s (g.padded s R y) z ↔ g.script s z = g.script s y :=
  (Record.pad_iff _ _ (Nat.clog_mono_right _ (Nat.succ_le_succ hg))).trans
    (g.accepts_iff s y z)

end Incidences

section
variable [Fintype Ω] [Fintype J] (y : Ω → B → Number d) (M : Ω → C → ℝ)
    (s : Seed U hU) (g : B → Incidences J)

def replies (x : B → Number d) := fun b => (g b).estimate s (x b)

def scripts (x : B → Number d) := fun b => (g b).script s (x b)

omit [Fintype Ω] in
theorem replies_eq (x z : B → Number d) (he : scripts s g x = scripts s g z) :
    replies s g x = replies s g z :=
  funext fun b => (g b).estimate_of_script s (congrFun he b)

theorem cylinder (hg : ∀ b, (g b).count ≤ R) (c : C) (x : B → Number d) :
    Observable (records hU R y M)
      (fun ω => if scripts s g (y ω) = scripts s g x then M ω c else 0) := by
  let e : Column hU R B C := ⟨s,fun b => (g b).padded s R (x b),c⟩
  have he : (fun ω => records hU R y M ω e) = fun ω =>
      if scripts s g (y ω) = scripts s g x then M ω c else 0 := by
    funext ω
    simp only [records,e,Incidences.padded_accepts _ _ (hg _)]
    simp only [scripts,funext_iff]
  rw [← he]
  exact Observable.entry _ _

theorem joint_test (hg : ∀ b, (g b).count ≤ R) (c : C) (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (he : ∀ i j, replies s g (y i) = replies s g (y j) → f i = f j) :
    Observable (records hU R y M) (fun ω => f ω * M ω c) := by
  let V := univ.image (fun i => scripts s g (y i))
  have hi (v : V) := mem_image.mp v.property
  let i (v : V) := (hi v).choose
  have hd (v : V) : scripts s g (y (i v)) = v.val := (hi v).choose_spec.2
  have hf' : (fun ω => f ω * M ω c) = fun ω => ∑ v : V,
      f (i v) * (if scripts s g (y ω) = scripts s g (y (i v)) then M ω c else 0) := by
    funext ω
    let a : V := ⟨scripts s g (y ω),mem_image_of_mem _ (mem_univ _)⟩
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · rw [if_pos (hd a).symm,he ω (i a) (replies_eq _ _ _ _ (hd a).symm)]
    intro v _ hv
    rw [if_neg (fun h => hv (Subtype.ext ((hd v).symm.trans h.symm))),mul_zero]
  rw [hf']
  exact Observable.sum _ fun v => (cylinder y M s g hg c (y (i v))).scale (hf _)

end

end
end IntervalSums.Upper.Uniform
