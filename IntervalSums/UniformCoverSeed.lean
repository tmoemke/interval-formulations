/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCoverSites
public import IntervalSums.UniformBinChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One seed for all the physical endpoint comparisons

The rows are independent of the objective. Their inequalities ensure
nonnegative site weights and retain the overlap bound on each anchor
even when the representation uses negative coefficients.
-/
namespace IntervalSums.TurnRead.Physical.Direct.Site
open Finset Classical Upper Upper.Uniform Upper.NamedKey.ExpandedPositions
  Comparison Flow Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m : ℕ} {I Ω : Type} [Fintype I] (G : Site n H m)
    (D : Heights n I H) (α : I → ℝ)

def coverLower : Number (digits n) :=
  ⟨G.lo.val, G.lo.isLt.trans_le ((Nat.le_succ _).trans (digits_spec _))⟩

def coverUpper : Number (digits n) :=
  ⟨G.hi.val+1,(Nat.succ_lt_succ G.hi.isLt).trans_le (digits_spec _)⟩

def sketch : Incidences (I × Bool) :=
  G.physicalCover (fun j => if D.levels.height j.1 = G.h.val then α j.1 else 0)
    D.anchor (scale n m)

def uses (j : I × Bool) : ℝ :=
  if G.h.val = D.levels.height j.1 ∧ G.covered (D.anchor j) then 1 else 0

def flag (R : RankData n H) : ℝ := if G.Realized R then 1 else 0

abbrev CoverSeed (n m : ℕ) := Seed (scale n m) (zero_lt_one.trans (scale_gt n m))

def sketchLoss (s : CoverSeed n m) :=
  (G.sketch D α).endpointLoss G.coverLower G.coverUpper s

theorem sketchLoss_nonneg (s : CoverSeed n m) : 0 ≤ G.sketchLoss D α s :=
  Incidences.loss_nonneg _ _ _ _ _

theorem sketch_mass :
    (G.sketch D α).mass = ∑ j : I × Bool, G.uses D j * |α j.1| := by
  refine sum_congr rfl fun j _ => ?_
  change |if G.covered (D.anchor j) then
    (if D.levels.height j.1 = G.h.val then α j.1 else 0) else 0| = _
  unfold uses
  by_cases hh : D.levels.height j.1 = G.h.val <;>
    by_cases hc : G.covered (D.anchor j) <;> simp [hh,hc,eq_comm (a := G.h.val)]

variable (m) in
def coverRows (D : Heights n I H) (X : Ω → RankData n H) (ω : Ω) :
    Site n H m ⊕ I × Bool → ℝ
  | .inl G => G.flag (X ω)
  | .inr j => 60 * U₀ n - ∑ G : Site n H m, G.flag (X ω) * G.uses D j

omit [Fintype I] in
theorem use_overlap (m : ℕ) (R : RankData n H) (j : I × Bool) :
    ∑ G : Site n H m, G.flag R * G.uses D j ≤ 60 * (U₀ n : ℝ) := by
  let h : Fin (H+1) := ⟨D.levels.height j.1,Nat.lt_succ_of_le (D.levels.height_le _)⟩
  have he (G : Site n H m) : G.flag R * G.uses D j =
      if G.Realized R ∧ G.h = h ∧ G.covered (D.anchor j) then (1:ℝ) else 0 := by
    have hh : G.h = h ↔ G.h.val = D.levels.height j.1 := Fin.ext_iff
    by_cases hr : G.Realized R <;> simp [flag,uses,hr,hh]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast overlap R m h (D.anchor j)

omit [Fintype I] in
theorem coverRows_nonneg (m : ℕ) (D : Heights n I H) (X : Ω → RankData n H)
    (ω : Ω) (c : Site n H m ⊕ I × Bool) : 0 ≤ coverRows m D X ω c := by
  cases c with
  | inl G => exact ite_nonneg zero_le_one le_rfl
  | inr j => exact sub_nonneg.mpr (use_overlap D m (X ω) j)

variable (σ : Site n H m → ℝ)

theorem weighted_mass
    (ho : ∀ j, ∑ G, σ G * G.uses D j ≤ 60 * (U₀ n : ℝ)) :
    ∑ G, σ G * (G.sketch D α).mass ≤ 120 * (U₀ n : ℝ) * Grid.total α := by
  simp_rw [sketch_mass,mul_sum,← mul_assoc]
  rw [sum_comm]
  calc
    _ ≤ ∑ j : I × Bool, (60 * (U₀ n : ℝ)) * |α j.1| := by
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (ho j) (abs_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type,Grid.total,mul_sum]
      exact sum_congr rfl fun i _ => by simp; ring

private theorem scale_mul :
    4 / (scale n m : ℝ) * (120 * (U₀ n : ℝ) * Grid.total α) =
      480 / (2:ℝ)^m * Grid.total α := by
  have hn : (0:ℝ) < U₀ n := by unfold U₀; positivity
  unfold scale
  push_cast
  field_simp
  ring

theorem weighted_seed (hn : ∀ G, 0 ≤ σ G)
    (hr : ∀ G, 0 < σ G → ∃ R, G.Realized R)
    (ho : ∀ j, ∑ G, σ G * G.uses D j ≤ 60 * (U₀ n : ℝ)) :
    ∃ s : CoverSeed n m, ∑ G, σ G * G.sketchLoss D α s ≤
      480 / (2:ℝ)^m * Grid.total α := by
  have hp := zero_lt_one.trans (scale_gt n m)
  have he (G : Site n H m) (hg : 0 < σ G) :
      (G.sketch D α).count = scale n m ∧
      (G.sketch D α).lo ≤ G.coverLower.val ∧ G.coverUpper.val ≤ (G.sketch D α).hi ∧
      G.coverLower.val ≤ G.coverUpper.val := by
    obtain ⟨R,hR⟩ := hr G hg
    obtain ⟨hl,hu⟩ := cover_bounds G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
    refine ⟨rfl,hl,hu,?_⟩
    change G.lo.val ≤ G.hi.val + 1
    rw [← hR.1,← hR.2.1]
    exact Nat.le_succ_of_le (R.block _ _).nonempty
  obtain ⟨s,hs⟩ := one_seed hp (scale_ge n m) hp le_rfl (fun G => G.sketch D α)
    coverLower coverUpper σ hn he
  refine ⟨s,hs.trans ?_⟩
  rw [← scale_mul (n := n)]
  exact mul_le_mul_of_nonneg_left (weighted_mass D α σ ho) (by positivity)

theorem loss_bound (R : RankData n H) (m : ℕ) (D : Heights n I H) (α : I → ℝ) :
    ∃ s : CoverSeed n m,
      ∑ G : Site n H m, (if G.Realized R then G.sketchLoss D α s else 0) ≤
        480 / (2:ℝ)^m * Grid.total α := by
  obtain ⟨s,hs⟩ := weighted_seed D α (fun G : Site n H m => G.flag R)
    (fun _ => ite_nonneg zero_le_one le_rfl)
    (fun G h => ⟨R,by by_contra ht; simp [flag,ht] at h⟩) (use_overlap D m R)
  exact ⟨s,by simpa only [flag,ite_mul,one_mul,zero_mul] using hs⟩

variable [Fintype Ω]

omit [Fintype I] in
theorem signed_use_overlap (m : ℕ) (D : Heights n I H) (X : Ω → RankData n H)
    (p : Ω → ℝ) (ht : ∑ ω, p ω = 1) (hp : Positive p (coverRows m D X)) (j : I × Bool) :
    ∑ G : Site n H m, eval p (fun ω => G.flag (X ω)) * G.uses D j ≤ 60 * (U₀ n : ℝ) := by
  have he := hp (.inr j)
  simp only [Signed.table,coverRows,Signed.eval,mul_sub,sum_sub_distrib] at he
  rw [← sum_mul,ht,one_mul] at he
  apply le_trans _ (sub_nonneg.mp he)
  exact le_of_eq (Signed.swap p (fun ω (G : Site n H m) => G.flag (X ω))
    (fun G => G.uses D j))

theorem signed_seed (m : ℕ) (D : Heights n I H) (α : I → ℝ)
    (X : Ω → RankData n H) (p : Ω → ℝ) (ht : ∑ ω, p ω = 1)
    (hp : Positive p (coverRows m D X)) :
    ∃ s : CoverSeed n m,
      ∑ G : Site n H m, eval p (fun ω => G.flag (X ω)) * G.sketchLoss D α s ≤
        480 / (2:ℝ)^m * Grid.total α := by
  refine weighted_seed D α (fun G : Site n H m => eval p (fun ω => G.flag (X ω)))
    (fun G => hp (.inl G)) ?_ (signed_use_overlap m D X p ht hp)
  intro G h
  by_contra! h'
  simp [eval,flag,h'] at h

theorem signed_loss_bound (m : ℕ) (D : Heights n I H) (α : I → ℝ)
    (X : Ω → RankData n H) (p : Ω → ℝ) (ht : ∑ ω, p ω = 1)
    (hp : Positive p (coverRows m D X)) :
    ∃ s : CoverSeed n m, eval p (fun ω =>
      ∑ G : Site n H m, if G.Realized (X ω) then G.sketchLoss D α s else 0) ≤
        480 / (2:ℝ)^m * Grid.total α := by
  obtain ⟨s,hs⟩ := signed_seed m D α X p ht hp
  have he := Signed.swap p (fun ω (G : Site n H m) => G.flag (X ω))
    (fun G => G.sketchLoss D α s)
  refine ⟨s,le_trans ?_ hs⟩
  exact le_of_eq (by simpa only [flag,ite_mul,one_mul,zero_mul,Signed.table] using he.symm)

end
end IntervalSums.TurnRead.Physical.Direct.Site

