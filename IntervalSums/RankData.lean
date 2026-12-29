/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Full
public import IntervalSums.Penalty

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Checked ranks and the error before rounding positions

`RankData.good_evaluation` is a simultaneous bound for all the addresses
of a word. The tree height, rank range and number of addresses are arbitrary.
It is an existence theorem for a good shift. There is no need to enumerate
the shifts in the dynamic program.
-/
namespace IntervalSums
open Finset
noncomputable section

/-- Query scales after any change of units, with the corresponding block heights. -/
structure Levels (I : Type) (H : ℕ) where
  scale : I → ℝ
  height : I → ℕ
  height_le : ∀ i, height i ≤ H
  pos : ∀ i, 0 < scale i
  upper : ∀ i, scale i ≤ 2 ^ height i
  lower : ∀ i, 2 ^ height i ≤ 2 * scale i

structure RankData (n H : ℕ) where
  r : Fin (n+1) → ℕ
  mono : Monotone r
  bound : ∀ t, r t < 2 ^ (H+1)

namespace RankData

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D) (L : Levels I H)
    (R : RankData n H)

def center (d : D) : ℕ := R.r (P.addr d).cut
def level (d : D) : ℕ := L.height (P.addr d).index

def checked (d : D) : ℝ :=
  let z := P.addr d
  let i := P.query z.index
  let s := L.scale z.index
  z.score.eval (answer s (R.r i.a) (R.r z.cut)) (answer s (R.r z.cut) (R.r i.b))

def full (m : ℕ) (d : D) : ℝ :=
  let z := P.addr d
  let i := P.query z.index
  Full.value z.score m H (level P L d) (L.scale z.index) (R.r i.a) (R.r z.cut) (R.r i.b)

theorem full_dist (m : ℕ) (d : D) :
    |R.checked P L d - R.full P L m d| ≤
      Shift.penalty H (level P L d) (Full.cap m) (R.center P d) (2^m) :=
  Full.value_dist (P.addr d).score m (Nat.le_succ_of_le (L.height_le _)) (R.bound _)
    (R.mono (P.addr d).left) (R.mono (P.addr d).right)
    (L.pos _) (L.upper _) (L.lower _)

variable [Fintype D]

def penalty (w : D → ℝ) (m : ℕ) : ℝ :=
  budget H (Full.cap m) (level P L) (R.center P) w (2^m)

theorem weighted_dist (w : D → ℝ) (m : ℕ) :
    (∑ d, |w d| * |R.checked P L d - R.full P L m d|) ≤ R.penalty P L w m :=
  sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (R.full_dist P L m d) (abs_nonneg _)

/-- We need these extra bounds only when constructing the exact shifted trees. -/
def shifted (hR : ∀ t, R.r t ≤ 2^H) (c : ℕ) (hc : c < 2^H) : RankData n H where
  r := fun t => R.r t + c
  mono := fun _ _ ht => Nat.add_le_add_right (R.mono ht) _
  bound := fun t => by rw [pow_succ]; have := hR t; omega

omit [Fintype D] in
theorem checked_shifted (hR : ∀ t, R.r t ≤ 2^H) (c : ℕ) (hc : c < 2^H) (d : D) :
    (R.shifted hR c hc).checked P L d = R.checked P L d := by
  simp [checked, shifted, answer_shift]

theorem good_evaluation (hR : ∀ t, R.r t ≤ 2^H) (w : D → ℝ) (m : ℕ) :
    ∃ c : ℕ, ∃ hc : c < 2^H,
      (∑ d, |w d| * |R.checked P L d - (R.shifted hR c hc).full P L m d|) ≤
        324 / 2^m * mass w := by
  obtain ⟨c, hc, hp⟩ := good_shift H (Full.cap m) (level P L) (R.center P) w
    (by positivity : 0 < (2:ℝ)^m)
  refine ⟨c, hc, ?_⟩
  have he := (R.shifted hR c hc).weighted_dist P L w m
  simp_rw [checked_shifted] at he
  exact he.trans hp

omit [Fintype D] in
/-- Mean error of an individual address for a uniform shift. -/
theorem mean_dist_uniform (hR : ∀ t, R.r t ≤ 2^H) (m : ℕ) (d : D) :
    (∑ c ∈ range (2 ^ H), if hc : c < 2^H then
      |R.checked P L d - (R.shifted hR c hc).full P L m d| else 0) ≤
      (2 : ℝ)^H * (324 / 2^m) := by
  apply le_trans _ (Shift.sum_penalty_le H (level P L d) (Full.cap m) (R.center P d)
    (by positivity : 0 < (2:ℝ)^m))
  refine sum_le_sum fun c hc => ?_
  rw [dif_pos (mem_range.mp hc)]
  have he := (R.shifted hR c (mem_range.mp hc)).full_dist P L m d
  rw [checked_shifted] at he
  exact he

end RankData
end
end IntervalSums
