/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Corrections
public import IntervalSums.Marks
public import IntervalSums.Shift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Full evaluation at the meetings

Here the inputs are the three checked integer ranks at an address. The
evaluation uses the unique matching blocks. `read_eq_estimate` shows why
a matching block can implement the read using just its list of marks.
The powers of two are indexed by `m`, so q₀ = 2^m and K = 2(m+1).
-/
namespace IntervalSums.Full
noncomputable section

def origin (h r : ℕ) := r / 2^h * 2^h

def read (h q r : ℕ) : ℝ :=
  (origin h r : ℝ) + ((q * (r - origin h r) / 2^h : ℕ) : ℝ) * (2:ℝ)^h / q

theorem read_eq_estimate (B : Marks.Block) {h q t : ℕ} (ht : B.lo ≤ t ∧ t ≤ B.hi)
    (hq : 0 < q) (hw : B.width = 2^h) (ho : B.origin = origin h (B.rank t)) :
    read h q (B.rank t) = B.estimate q t := by
  simp [Marks.Block.estimate, B.count_eq hq ht, ho, hw, read]

theorem origin_bounds (h r : ℕ) : origin h r ≤ r ∧ r < origin h r + 2^h := by
  have hp : (0 : ℕ) < 2 ^ h := by positivity
  have hh := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (r / 2^h))
  rw [Nat.succ_mul] at hh
  exact ⟨Nat.div_mul_le_self _ _, hh⟩

theorem read_dist (h r : ℕ) {q : ℕ} (hq : 0 < q) :
    |(r : ℝ) - read h q r| ≤ (2:ℝ)^h / q := by
  let B : Marks.Block := ⟨fun _ => r, 0, 0, origin h r, 2^h, le_rfl,
    fun _ _ _ _ _ => le_rfl, fun _ _ _ => origin_bounds h r⟩
  have ht : B.lo ≤ 0 ∧ 0 ≤ B.hi := ⟨le_rfl, le_rfl⟩
  rw [abs_sub_comm, show read h q r = B.estimate q 0 from read_eq_estimate B ht hq rfl rfl]
  simpa only [B, Nat.cast_pow, Nat.cast_ofNat] using (B.estimate_error hq ht).le

theorem far {a b h : ℕ} {s : ℝ} (hs : 0 < s) (hS : s ≤ 2^h)
    (hf : ¬ b / 2^h ≤ a / 2^h + 1) : answer s a b = 1 := by
  have hd : a / 2^h + 1 + 1 ≤ b / 2^h := by omega
  have hn := Nat.mul_le_mul_right (2^h) hd
  rw [Nat.add_mul, Nat.add_mul, one_mul] at hn
  have ha := (origin_bounds h a).2
  have hb := (origin_bounds h b).1
  unfold origin at ha hb
  have hsum : a + 2^h ≤ b := by omega
  have h' : (a : ℝ) + (2 : ℝ)^h ≤ b := by exact_mod_cast hsum
  exact answer_saturated hs (by linarith)

def cap (m : ℕ) : ℕ := 2 * (m + 1)

def resolution (m k : ℕ) : ℕ := 2 ^ (m - k/2)

/-- The unchecked correction at the original ranks. -/
def exactPart (F : Score) (p : Part) (s : ℝ) (x r y : ℕ) : ℝ :=
  F.correction p (answer s x r) (answer s r y)

/-- One correction, when all three of the supplied ranks are used.
For a one-sided term, the caller repeats the middle rank on the unused side. -/
def atMeeting (F : Score) (p : Part) (m H h : ℕ) (s : ℝ) (x r y : ℕ) : ℝ :=
  let k := Shift.meeting (x / 2^h) (r / 2^h) (y / 2^h) (H + 1 - h)
  let q := resolution m k
  if k < cap m then
    F.correction p (answer s (read h q x) (read h q r)) (answer s (read h q r) (read h q y))
  else 0

theorem atMeeting_dist (F : Score) (p : Part) (m : ℕ) {H h x r y : ℕ} {s : ℝ}
    (hh : h ≤ H + 1) (hy : y < 2 ^ (H + 1)) (hxr : x ≤ r) (hry : r ≤ y)
    (hl : r / 2 ^ h ≤ x / 2 ^ h + 1) (hr : y / 2 ^ h ≤ r / 2 ^ h + 1)
    (hs : 0 < s) (hS : 2^h ≤ 2*s) :
    3 * |exactPart F p s x r y - atMeeting F p m H h s x r y| ≤
      Shift.penalty H h (cap m) r (2^m) := by
  let k := Shift.meeting (x / 2^h) (r / 2^h) (y / 2^h) (H + 1 - h)
  have hk := Shift.meeting_record (K := cap m) hh hy hxr hry hl hr
  have hp := Shift.le_penalty (q := (2:ℝ)^m) (by positivity) hk
  change 36 * 2 ^ (min k (cap m) / 2) / (2:ℝ)^m ≤ _ at hp
  unfold atMeeting
  dsimp only
  by_cases h : k < cap m
  · rw [if_pos h]
    rw [min_eq_left h.le] at hp
    have hq : 0 < resolution m k := by unfold resolution; positivity
    have hd := F.correction_dist p hs hS (by exact_mod_cast hq : (0:ℝ) < resolution m k)
      (read_dist _ x hq) (read_dist _ r hq) (read_dist _ y hq)
    apply le_trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 3))
    apply le_trans _ hp
    have e : (resolution m k : ℝ) * (2:ℝ)^(k/2) = 2^m := by
      unfold resolution
      unfold cap at h
      push_cast
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hqr : (0:ℝ) < resolution m k := by exact_mod_cast hq
    field_simp
    linarith
  · rw [if_neg h, sub_zero]
    rw [min_eq_right (not_lt.mp h)] at hp
    have hc : cap m / 2 = m+1 := by unfold cap; omega
    rw [hc, pow_succ] at hp
    have e : (36:ℝ) * (2^m * 2) / 2^m = 72 := by field_simp; ring
    rw [e] at hp
    unfold exactPart answer
    linarith [F.correction_bound p (clip_mem (((r:ℝ) - x) / s)) (clip_mem (((y:ℝ) - r) / s))]

/-- The middle rank is used as a dummy endpoint in the unused argument. -/
def part (F : Score) (p : Part) (m H h : ℕ) (s : ℝ) (x r y : ℕ) : ℝ :=
  let a := if p = .right then r else x
  let b := if p = .left then r else y
  if r / 2^h ≤ a / 2^h + 1 ∧ b / 2^h ≤ r / 2^h + 1 then
    atMeeting F p m H h s a r b
  else 0

theorem part_dist (F : Score) (p : Part) (m : ℕ) {H h x r y : ℕ} {s : ℝ}
    (hh : h ≤ H + 1) (hy : y < 2 ^ (H + 1)) (hxr : x ≤ r) (hry : r ≤ y)
    (hs : 0 < s) (hlo : s ≤ 2^h) (hhi : 2^h ≤ 2*s) :
    3 * |exactPart F p s x r y - part F p m H h s x r y| ≤
      Shift.penalty H h (cap m) r (2^m) := by
  let a := if p = .right then r else x
  let b := if p = .left then r else y
  have ha : a ≤ r := by unfold a; split <;> omega
  have hb : r ≤ b := by unfold b; split <;> omega
  have hb' : b ≤ y := by unfold b; split <;> omega
  have hx : exactPart F p s x r y = exactPart F p s a r b := by
    cases p <;> simp [a, b, exactPart, Score.correction]
  rw [hx]
  unfold part
  dsimp only
  by_cases hnear : r / 2^h ≤ a / 2^h + 1 ∧ b / 2^h ≤ r / 2^h + 1
  · rw [if_pos hnear]
    exact atMeeting_dist F p m hh (lt_of_le_of_lt hb' hy) ha hb hnear.1 hnear.2 hs hhi
  · rw [if_neg hnear]
    have hfar := hnear
    have hz : exactPart F p s a r b = 0 := by
      unfold exactPart
      by_cases hl : r / 2^h ≤ a / 2^h + 1
      · have hr := fun hr => hfar ⟨hl, hr⟩
        rw [far hs hlo hr]
        apply F.saturated_right
        intro he
        exact hr (by simp [b, he])
      · rw [far hs hlo hl]
        apply F.saturated_left
        intro he
        exact hl (by simp [a, he])
    rw [hz, sub_zero, abs_zero, mul_zero]
    exact Shift.penalty_nonneg _ _ _ _ (by positivity)

/-- Evaluation before rounding mark positions. Each term has its own meeting. -/
def value (F : Score) (m H h : ℕ) (s : ℝ) (x r y : ℕ) : ℝ :=
  F.eval 1 1 + part F .left m H h s x r y +
    part F .right m H h s x r y + part F .joint m H h s x r y

/-- The directional penalty pays for the actual three-term evaluation, including
the case of a meeting past the cap and the case of one saturated argument. -/
theorem value_dist (F : Score) (m : ℕ) {H h x r y : ℕ} {s : ℝ}
    (hh : h ≤ H + 1) (hy : y < 2 ^ (H + 1)) (hxr : x ≤ r) (hry : r ≤ y)
    (hs : 0 < s) (hlo : s ≤ 2^h) (hhi : 2^h ≤ 2*s) :
    |F.eval (answer s x r) (answer s r y) - value F m H h s x r y| ≤
      Shift.penalty H h (cap m) r (2^m) := by
  have he (p : Part) := abs_le.mp ((le_div_iff₀' (by norm_num : (0:ℝ) < 3)).mpr
    (part_dist F p m hh hy hxr hry hs hlo hhi))
  have hl := he .left
  have hr := he .right
  have hj := he .joint
  unfold exactPart at hl hr hj
  rw [F.decompose, value, abs_le]
  constructor <;> linarith

end
end IntervalSums.Full
