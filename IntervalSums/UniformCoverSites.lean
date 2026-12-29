/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCoverBlocks
public import IntervalSums.PacketSignedSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Charging endpoint comparisons by occupied physical covers

Distinct sites realized at one height have distinct ordered pairs
of occupied blocks. Summing the overlap bound against any family
of incidence weights pays for all realized comparisons at once.
-/
namespace IntervalSums.TurnRead.Physical.Direct.Site
open Finset Classical Upper Upper.Uniform Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (G : Site n H m) (R : RankData n H)

def physicalCover (w : J → ℝ) (cut : J → ℕ) (count : ℕ) :=
  cover w cut count G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)

def covered (t : ℕ) :=
  coverLo G.lo.val (G.hi.val+1) G.left.val (G.right.val+1) ≤ t ∧
  t < coverHi G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)

theorem neighbors (hg : G.Realized R) :
    G.src R ≤ G.dst R+1 ∧ G.dst R ≤ G.src R+1 := by
  have he := hg.2.2.2.2
  cases hd : G.dir with
  | none =>
    rw [hd] at he
    rw [he.2]
    omega
  | some b =>
    rw [hd] at he
    have hh := he.2.2.1
    split at hh <;> omega

private theorem recover (hg : G.Realized R) :
    G.dir = (if G.src R = G.dst R then none else some (decide (G.dst R < G.src R))) := by
  have he := hg.2.2.2.2
  cases hd : G.dir with
  | none =>
    rw [hd] at he
    rw [if_pos he.2]
  | some b =>
    rw [hd] at he
    have hh := he.2.2.1
    cases b
    · change G.src R+1 = G.dst R at hh
      simp [show G.src R ≠ G.dst R by omega,show ¬ G.dst R < G.src R by omega]
    change G.dst R+1 = G.src R at hh
    simp [show G.src R ≠ G.dst R by omega,show G.dst R < G.src R by omega]

theorem realized_pair_unique {F : Site n H m} (hg : G.Realized R) (hf : F.Realized R)
    (hh : G.h = F.h) (hi : G.src R = F.src R) (hj : G.dst R = F.dst R) : G = F := by
  have hd : G.dir = F.dir := by rw [G.recover R hg,F.recover R hf,hi,hj]
  have hu := hg.2.2.2.2
  have hv := hf.2.2.2.2
  rw [hd,hh,hj] at hu
  have he : G.d = F.d := by
    cases e : F.dir with
    | none =>
      rw [e] at hu hv
      exact hu.1.trans hv.1.symm
    | some b =>
      rw [e] at hu hv
      exact hu.2.2.2.trans hv.2.2.2.symm
  apply Site.ext hh hd he
  · exact Fin.ext (by rw [← hg.1,← hf.1,hh,hi])
  · exact Fin.ext (by rw [← hg.2.1,← hf.2.1,hh,hi])
  · exact Fin.ext (by rw [← hg.2.2.1,← hf.2.2.1,hh,hj])
  · exact Fin.ext (by rw [← hg.2.2.2.1,← hf.2.2.2.1,hh,hj])

theorem hit {t : ℕ} (hg : G.Realized R) (ht : G.covered t) :
    R.coverHit G.h.val t (G.src R) (G.dst R) := by
  unfold RankData.coverHit
  dsimp only
  rw [hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1]
  exact cover_inside (fun _ : Unit => 0) (fun _ => 0) 0 _ _ _ _ _ ht

theorem overlap (m : ℕ) (h : Fin (H+1)) (t : ℕ) :
    (univ.filter (fun G : Site n H m => G.Realized R ∧ G.h = h ∧ G.covered t)).card
      ≤ 60 * U₀ n := by
  let s := univ.filter (fun G : Site n H m => G.Realized R ∧ G.h = h ∧ G.covered t)
  let f (G : Site n H m) := (G.src R,G.dst R)
  have he : Set.InjOn f s := by
    intro G hg F hf e
    obtain ⟨hg,hl,_⟩ := (mem_filter.mp hg).2
    obtain ⟨hf,hu,_⟩ := (mem_filter.mp hf).2
    exact G.realized_pair_unique R hg hf (hl.trans hu.symm) (congrArg Prod.fst e)
      (congrArg Prod.snd e)
  rw [← card_image_of_injOn he]
  apply R.cover_pairs_le h.val t
  intro p hp
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hl,ht⟩ := (mem_filter.mp hg).2
  rw [← hl]
  exact ⟨R.index_mem _ _,R.index_mem _ _,G.neighbors R hr,G.hit R hr ht⟩

def coverMass (w : Fin (H+1) → J → ℝ) (cut : Fin (H+1) → J → ℕ) (count : ℕ) :=
  if G.Realized R then (G.physicalCover (w G.h) (cut G.h) count).mass else 0

theorem coverMass_le (m : ℕ) (w : Fin (H+1) → J → ℝ)
    (cut : Fin (H+1) → J → ℕ) (count : ℕ) :
    (∑ G : Site n H m, G.coverMass R w cut count) ≤
      60 * (U₀ n : ℝ) * ∑ h, Grid.total (w h) := by
  let f (h : Fin (H+1)) (j : J) (G : Site n H m) :=
    if G.Realized R ∧ G.h = h ∧ G.covered (cut h j) then |w h j| else 0
  have he (G : Site n H m) : G.coverMass R w cut count = ∑ h, ∑ j, f h j G := by
    rw [sum_eq_single G.h]
    · unfold coverMass
      by_cases hg : G.Realized R
      · rw [if_pos hg]
        refine sum_congr rfl fun j _ => ?_
        change |if G.covered (cut G.h j) then w G.h j else 0| = _
        simp [f,hg,apply_ite abs]
      simp [f,hg]
    · intro h _ hn
      simp [f,Ne.symm hn]
    simp
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [sum_comm,Grid.total,mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast overlap R m h (cut h j)) (abs_nonneg _)

/-- Both anchors contribute, even when the two physical cuts coincide. -/
theorem anchorMass_le (m : ℕ) (D : Heights n I H) (α : I → ℝ) (count : ℕ) :
    (∑ G : Site n H m, if G.Realized R then
      (G.physicalCover (fun j => if D.levels.height j.1 = G.h.val then α j.1 else 0)
        D.anchor count).mass else 0) ≤
      120 * (U₀ n : ℝ) * Grid.total α := by
  let w (h : Fin (H+1)) (j : I × Bool) :=
    if D.levels.height j.1 = h.val then α j.1 else 0
  apply (coverMass_le R m w (fun _ => D.anchor) count).trans
  have he : ∑ h, Grid.total (w h) = 2 * Grid.total α := by
    unfold Grid.total
    rw [sum_comm]
    have hj (j : I × Bool) : ∑ h, |w h j| = |α j.1| := by
      let k : Fin (H+1) := ⟨D.levels.height j.1,Nat.lt_succ_of_le (D.levels.height_le _)⟩
      rw [sum_eq_single k]
      · simp [w,k]
      · intro h _ hn
        simp [w,show D.levels.height j.1 ≠ h.val from fun e => hn (Fin.ext e.symm)]
      simp
    simp_rw [hj]
    rw [Fintype.sum_prod_type,mul_sum]
    exact sum_congr rfl fun i _ => by simp [two_mul]
  rw [he]
  exact le_of_eq (by ring)

end
end IntervalSums.TurnRead.Physical.Direct.Site

