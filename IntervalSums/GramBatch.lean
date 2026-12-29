/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateMeasured
public import IntervalSums.GramPaddedScripts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting all calls to the frame enumerator

The supplemental list is built once. Each choice of a tuple, a header and,
where applicable, a comparison script can require its own frame. Charge
a visit even for an empty list. The estimates allow the frame to depend
on every part of the index and do not require shared computation.
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform Enumerate
noncomputable section

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def batch (jobs width : ℕ) := (jobs+1) * (charge width+1)

theorem batch_card {E : Type} {jobs width main : ℕ}
    (hE : Nat.card E ≤ width) (hm : main ≤ jobs * width) :
    main + Nat.card E ≤ batch jobs width := by
  apply (Nat.add_le_add hm hE).trans
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (Nat.le_succ (charge width)))

/-- The extra unit in each summand counts the invocation of the enumerator. -/
theorem batch_charge {J E : Type} [Fintype J] [Flat E]
    {F : J → Type} [∀ j, Flat (F j)] (xs : List E) (ys : ∀ j, List (F j))
    {width : ℕ} (hx : xs.length ≤ width) (hy : ∀ j, (ys j).length ≤ width) :
    (∑ j, ((ys j).length + (Flat.arrange (ys j)).2 + 1)) +
      (xs.length + (Flat.arrange xs).2 + 1) ≤ batch (Nat.card J) width := by
  have one {T : Type} [Flat T] (zs : List T) (hz : zs.length ≤ width) :
      zs.length + (Flat.arrange zs).2 + 1 ≤ charge width + 1 :=
    Nat.succ_le_succ (Nat.add_le_add hz (Flat.arrange_cost zs hz))
  rw [batch,Nat.succ_mul,Nat.card_eq_fintype_card]
  refine Nat.add_le_add ?_ (one xs hx)
  refine (sum_le_card_nsmul _ _ (charge width + 1) (fun j _ => one (ys j) (hy j))).trans_eq ?_
  rw [card_univ,smul_eq_mul]

variable {n m M e : ℕ} {Y K : Type} [Fintype Y] [Fintype K]

abbrev Frames (f : Y → K → FramePlan n m M e) :=
  Σ y : Y, Σ w : K, (f y w).Column

theorem frames_card (f : Y → K → FramePlan n m M e) :
    Nat.card (Frames f) ≤ Nat.card (Y × K) * FramePlan.proposals m M e := by
  rw [Nat.card_prod,mul_assoc]
  have h := FramePlan.sigma_real f (B := FramePlan.proposals m M e)
    (fun y w => Nat.cast_le.mpr ((f y w).length.symm.trans_le (f y w).candidates_le))
  exact_mod_cast h

abbrev Scripts (n m e : ℕ) :=
  Uniform.Column (zero_lt_one.trans (scale_gt n m)) (Uniform.scale n m)
    (Location m e × Bool) Unit

theorem scripts_mul (D : Type) :
    Nat.card (Uniform.Column (zero_lt_one.trans (scale_gt n m)) (Uniform.scale n m)
      (Location m e × Bool) D) = Nat.card (Scripts n m e) * Nat.card D := by
  simp only [Scripts,Uniform.Column,Nat.card_prod,Nat.card_eq_fintype_card (α := Unit),
    Fintype.card_unit,mul_one,mul_assoc]

open TurnRead.Physical TurnRead.Physical.Direct
variable {S A I Z : Type} [Fintype I] [Fintype Z] (P : Instance n A S I Z) {ε : ℝ}
    (V : Scale.Reduction n (Scale.scales P) ε) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool)

def localBatch (Y : Type) (m M e : ℕ) :=
  batch (Nat.card (Y × FullKey n m M e))
    (localWork m M P V μ hμ weighted + FramePlan.proposals m M e)

def codedBatch (Y : Type) (m M e : ℕ) :=
  batch (Nat.card (Scripts n m e × Y × Skeleton n m e))
    (codedWork m M P V μ hμ + FramePlan.proposals m M e)

theorem local_card (f : Y → FullKey n m M e → FramePlan n m M e) :
    Nat.card (Frames f ⊕ Extra m M P V μ hμ weighted) ≤ localBatch P V μ hμ weighted Y m M e := by
  classical
  letI : ∀ y w, Fintype (f y w).Column := fun y w => (f y w).alphabet
  rw [Nat.card_sum]
  exact batch_card ((local_members m M P V μ hμ weighted).trans (Nat.le_add_right _ _))
    ((frames_card f).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

theorem coded_card (f : Y → Skeleton n m e → FramePlan n m M e) :
    Nat.card (Uniform.Column (zero_lt_one.trans (scale_gt n m)) (Uniform.scale n m)
        (Location m e × Bool) (Frames f) ⊕ Build.CompressedExtra P V μ hμ m M) ≤
      codedBatch P V μ hμ Y m M e := by
  classical
  letI : ∀ y w, Fintype (f y w).Column := fun y w => (f y w).alphabet
  rw [Nat.card_sum,scripts_mul]
  refine batch_card ((coded_members m M P V μ hμ).trans (Nat.le_add_right _ _)) ?_
  rw [Nat.card_prod (α := Scripts n m e),mul_assoc]
  exact Nat.mul_le_mul_left _ ((frames_card f).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

end
end IntervalSums.Signed.Gram.Candidates
