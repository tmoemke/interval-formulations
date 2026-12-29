/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalProbe
public import IntervalSums.GramRationalRawBits
public import IntervalSums.GramAllowance
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Visits in a physical reader

The inner loop of `Transcript.factor` is over the recorded slots, including
absent probes. Retention uses a scan over potential ancestors for each
selected pivot and a traversal of the pivot tree. Boundary lookup can scan
the entire boundary set. We charge a rectangular traversal, allowing a
separate scan for each boundary and a complete path traversal per check.
The state enumeration uses `Enumerate.rows`, with its own visit counter.
Neither the number of possible probe arguments nor the number of arbitrary
functions on the boundary set is a loop bound.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Finset Upper Lower Mixed Enumerate Anchor.Subdivision.Slice
  Anchor.Subdivision.Slice.Rational Comparison.Pivot.Band Comparison.Pivot Comparison.Batch

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {B n H m M a D d f U s b : ℕ}

def checks (pivots retained sites depth slots lists : ℕ) :=
  (pivots+1)^3 * (retained+1) * (sites+1)^2 * (depth+2) * (slots+1) * (lists+1)

def probes (a s b U : ℕ) :=
  Fintype.card (Budget.Name (perfect a).size (walks s b) × Comparison.Slot (Comparison.steps U))

def transcript (c : Cell) (u : Row a D d f c.real s b U) :=
  let r := (Transcript.sites c u).card
  checks (perfect a).size (retained (perfect a) u.1.val).card r f (probes a s b U)
    (Enumerate.rows ((perfect a).size+1) r).visits

def panel (c : Cell) (u : Marking a D d f) :=
  let r := (Panel.sites u c).card
  checks (perfect a).size u.1.val.card r f 0 (Enumerate.rows ((perfect a).size+1) r).visits

def maxProbes (m M : ℕ) :=
  (2^m * (2^m * (m+2)^2)) * (3 * Comparison.steps (Upper.U M (Full.cap m)) + 1)

def maxLists (m : ℕ) := (1+3*2^m*(8*2^m)) * (2^(2^m))^9

def record (n m M : ℕ) :=
  checks (2^m) (2^m) (8*2^m) (Packets.digits n) (maxProbes m M) (maxLists m)

private theorem probes_le (ha : a ≤ m) (hs : s ≤ 2^a) (hb : b ≤ a)
    (hu : U ≤ Upper.U M (Full.cap m)) : probes a s b U ≤ maxProbes m M := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hp := (perfect_size a).trans_le ((Nat.sub_le ..).trans ht)
  have he : Comparison.steps U ≤ Comparison.steps (Upper.U M (Full.cap m)) :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ hu)
  simp only [probes,Budget.Name,Fintype.card_prod,Fintype.card_fin,
    Comparison.slots_card,walks,maxProbes]
  exact Nat.mul_le_mul (Nat.mul_le_mul hp (Nat.mul_le_mul (hs.trans ht)
    (Nat.pow_le_pow_left (by omega) _))) (Nat.succ_le_succ (Nat.mul_le_mul_left _ he))

private theorem lists_le {r : ℕ} (ha : a ≤ m) (hr : r ≤ 8*2^m) :
    (Enumerate.rows ((perfect a).size+1) r).visits ≤ maxLists m := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  refine (list_visits ..).trans (Nat.mul_le_mul ?_ ?_)
  · exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hr) _
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem checks_le {p k r t : ℕ} (ha : a ≤ m) (hp : p ≤ 2^m) (hk : k ≤ 2^m)
    (hr : r ≤ 8*2^m) (hf : f ≤ Packets.digits n) (ht : t ≤ maxProbes m M) :
    checks p k r f t (Enumerate.rows ((perfect a).size+1) r).visits ≤ record n m M := by
  have h := lists_le ha hr
  unfold record checks
  gcongr

theorem transcript_le (c : Cell) (u : Row a D d f c.real s b U)
    (ha : a ≤ m) (hf : f ≤ Packets.digits n) (hs : s ≤ 2^a) (hb : b ≤ a)
    (hu : U ≤ Upper.U M (Full.cap m)) : transcript c u ≤ record n m M := by
  have hp := (perfect_size a).trans_le ((Nat.sub_le ..).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha))
  have hk := (card_le_univ ((perfect a).kept u.1.val)).trans
    ((Fintype.card_fin _).trans_le hp)
  rw [transcript,retained_eq]
  exact checks_le ha hp hk ((card_eq (Transcript.sites_eq c u)).trans_le
    (u.sites_bound.trans (Nat.mul_le_mul (by decide) hk))) hf (probes_le ha hs hb hu)

theorem panel_le (c : Cell) (u : Marking a D d f) (ha : a ≤ m)
    (hf : f ≤ Packets.digits n) : panel c u ≤ record n m M := by
  have hp := (perfect_size a).trans_le ((Nat.sub_le ..).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha))
  have hk := (card_le_univ u.1.val).trans ((Fintype.card_fin _).trans_le hp)
  exact checks_le ha hp hk ((card_eq (Panel.sites_eq u c)).trans_le
    ((u.sites_bound c.real).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))))
    hf (Nat.zero_le _)

theorem moment_le (h : Allowance B n H m) (p : Exponent) {Q : ℝ} (hQ : 1 ≤ Q) :
    Within B (moment p n Q) 4 := by
  have hb : beta p n Q ≤ logTwo (1 + n/Q) := by
    cases p <;> first | exact min_le_right .. | exact le_rfl
  have hm : moment p n Q ≤ 4 + 2*n := by
    have hl := log_bound (show (0:ℝ) < 1 + n/Q by positivity)
    have he := (moment_bounds p n (zero_lt_one.trans_le hQ)).2.2
    have hh : (moment p n Q:ℝ) ≤ ((4 + 2*n:ℕ):ℝ) := by
      push_cast
      linarith [div_le_self (Nat.cast_nonneg (α := ℝ) n) hQ]
    exact_mod_cast hh
  exact hm.trans (Within.add h.two (Within.one (le_trans (by decide : 4 ≤ 60) h.room))
    ((Within.one h.two).mul (Within.one h.length)))

theorem maxU_le (h : Allowance B n H m) (hM : Within B M 4) :
    Within B (Upper.U M (Full.cap m)) 60 := by
  have h₆ := Within.one (le_trans (by decide : 6 ≤ 60) h.room)
  have h₁₀ := Within.one (le_trans (by decide : 10 ≤ 60) h.room)
  exact (((hM.add h.two (Within.one h.cap)).add h.two h₆).add h.two h₁₀).pow 6

theorem steps_le {e : ℕ} (h : 128 ≤ B) (hu : Within B U e) :
    Within B (Comparison.steps U) (1+e) :=
  (Within.one h).mul (show Within B (Nat.clog 2 U) e from
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hu)

theorem probes_within (h : Allowance B n H m) (hB : 128 ≤ B) (hM : Within B M 4) :
    Within B (maxProbes m M) 72 := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₃ := Within.one (show 3 ≤ B by omega)
  have ht := steps_le hB (maxU_le h hM)
  have hm := Within.one h.marks
  have he := (Within.one (Nat.lt_two_pow_self.le.trans h.marks)).add h.two (Within.one h.two)
  exact (hm.mul (hm.mul (he.pow 2))).mul ((h₃.mul ht).add h.two h₁)

theorem lists_within (h : Allowance B n H m) : Within B (maxLists m) 15 := by
  have h₁ := Within.one (le_trans (by decide : 1 ≤ 60) h.room)
  have h₃ := Within.one (le_trans (by decide : 3 ≤ 60) h.room)
  have h₈ := Within.one (le_trans (by decide : 8 ≤ 60) h.room)
  have hm := Within.one h.marks
  exact (h₁.add h.two ((h₃.mul hm).mul (h₈.mul hm))).mul ((Within.one h.subsets).pow 9)

theorem digits_le (h : Allowance B n H m) : Within B (Packets.digits n) 4 := by
  have hd : Packets.digits n ≤ 5*n+2 := by
    have ht : Nat.clog 2 (5*n+1) ≤ 5*n+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold Packets.digits
    omega
  exact hd.trans (Within.add h.two
    ((Within.one (le_trans (by decide : 5 ≤ 60) h.room)).mul (Within.one h.length))
    (Within.one h.two))

theorem record_le (h : Allowance B n H m) (hB : 128 ≤ B) (hM : Within B M 4) :
    Within B (record n m M) 120 := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₈ := Within.one (show 8 ≤ B by omega)
  have hp := (Within.one h.marks).add h.two h₁
  have hs := (h₈.mul (Within.one h.marks)).add h.two h₁
  have hf := (digits_le h).add h.two (Within.one h.two)
  have ht := (probes_within h hB hM).add h.two h₁
  have hl := (lists_within h).add h.two h₁
  exact Within.raise h.two (((((hp.pow 3).mul hp).mul (hs.pow 2)).mul hf).mul ht |>.mul hl)
    (by decide)

end IntervalSums.Signed.Gram.ReaderCost
