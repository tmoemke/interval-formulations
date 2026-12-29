/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The three corrections at a score address

Components involving a saturated answer vanish. The two one-sided terms
can therefore be evaluated at different meetings from the joint term.
-/
namespace IntervalSums
noncomputable section

inductive Part where
  | left | right | joint
  deriving DecidableEq

namespace Score

variable (F : Score)

def correction : Part → ℝ → ℝ → ℝ
  | .left, u, _ => F.eval u 1 - F.eval 1 1
  | .right, _, v => F.eval 1 v - F.eval 1 1
  | .joint, u, v => F.eval u v - F.eval u 1 - F.eval 1 v + F.eval 1 1

theorem decompose (u v : ℝ) :
    F.eval u v = F.eval 1 1 + F.correction .left u v +
      F.correction .right u v + F.correction .joint u v := by
  simp only [correction]
  ring

theorem saturated_left (v : ℝ) {p : Part} (hp : p ≠ .right) :
    F.correction p 1 v = 0 := by
  cases p <;> simp_all [correction]

theorem saturated_right (u : ℝ) {p : Part} (hp : p ≠ .left) :
    F.correction p u 1 = 0 := by
  cases p <;> simp_all [correction]

private theorem unit : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

theorem oscillation {u v u' v' : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hu' : u' ∈ Set.Icc (0 : ℝ) 1)
    (hv' : v' ∈ Set.Icc (0 : ℝ) 1) : |F.eval u v - F.eval u' v'| ≤ 1 := by
  apply (F.lip hu hv hu' hv').trans
  simp only [Set.mem_Icc] at *
  rw [max_le_iff, abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem correction_bound (p : Part) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : |F.correction p u v| ≤ 2 := by
  cases p with
  | left => exact (F.oscillation hu unit unit unit).trans (by norm_num)
  | right => exact (F.oscillation unit hv unit unit).trans (by norm_num)
  | joint =>
    have h₁ := abs_le.mp (F.oscillation hu hv hu unit)
    have h₂ := abs_le.mp (F.oscillation unit hv unit unit)
    rw [correction, abs_le]
    constructor <;> linarith

theorem correction_lip (p : Part) {u v u' v' δ : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (hv' : v' ∈ Set.Icc (0 : ℝ) 1)
    (huu : |u - u'| ≤ δ) (hvv : |v - v'| ≤ δ) :
    |F.correction p u v - F.correction p u' v'| ≤ 3 * δ := by
  have hd := (abs_nonneg _).trans huu
  have hz : |(1 : ℝ) - 1| ≤ δ := by simpa using hd
  have h₀ := abs_le.mp ((F.lip hu hv hu' hv').trans (max_le huu hvv))
  have h₁ := abs_le.mp ((F.lip hu unit hu' unit).trans (max_le huu hz))
  have h₂ := abs_le.mp ((F.lip unit hv unit hv').trans (max_le hz hvv))
  cases p <;> simp only [correction, abs_le] <;> constructor <;> linarith

/-- A rank error at each of three cuts costs at most 12/q in a correction.
All three estimates may move, including the cut shared by both answers. -/
theorem correction_dist (p : Part) {s S q a j b a' j' b' : ℝ}
    (hs : 0 < s) (hS : S ≤ 2*s) (hq : 0 < q)
    (ha : |a - a'| ≤ S / q) (hj : |j - j'| ≤ S / q) (hb : |b - b'| ≤ S / q) :
    |F.correction p (answer s a j) (answer s j b) -
      F.correction p (answer s a' j') (answer s j' b')| ≤ 12 / q := by
  have h := F.correction_lip p (clip_mem _) (clip_mem _) (clip_mem _) (clip_mem _)
    (answer_dist hs ha hj) (answer_dist hs hj hb)
  apply h.trans
  field_simp
  linarith

end Score
end
end IntervalSums
