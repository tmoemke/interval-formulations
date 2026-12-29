/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Grid
public import IntervalSums.Slot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted anchor cells

Each anchor occurrence is indexed separately, including tied positions
and both ends of a singleton. The argument of the coordinate is shifted
by one: T 0 is the value just before cut zero.
-/

namespace IntervalSums.Anchor
open Finset
noncomputable section

structure Cell where
  lo : ℝ
  width : ℝ
  nonneg : 0 ≤ width

def Cell.Contains (c : Cell) (v : ℝ) := c.lo ≤ v ∧ v < c.lo + c.width

def Cell.Entire (c : Cell) (T : ℕ → ℝ) (a : ℕ) :=
  c.lo ≤ T a ∧ T (a+1) < c.lo + c.width

def Separated (T : ℕ → ℝ) := ∀ a, T a + 1 ≤ T (a+1)

theorem Separated.strict {T : ℕ → ℝ} (h : Separated T) : StrictMono T :=
  strictMono_nat_of_lt_succ fun i => by linarith [h i]

theorem Cell.Entire.wide {c : Cell} {T : ℕ → ℝ} {a : ℕ}
    (h : c.Entire T a) (ht : Separated T) : 1 < c.width := by
  linarith [h.1, h.2, ht a]

section Coordinate
variable {A : Type} [Fintype A] (n : ℕ) (μ : ℝ) (w : A → ℝ) (cut : A → ℕ)

def coord (t : ℕ) : ℝ := (t : ℝ) + n / μ * Grid.massBelow w cut t

@[simp] theorem coord_zero : coord n μ w cut 0 = 0 := by
  simp [coord, Grid.massBelow]

theorem increment {l r : ℕ} :
    r - (l : ℝ) + n / μ * (Grid.massBelow w cut r - Grid.massBelow w cut l) =
      coord n μ w cut r - coord n μ w cut l := by
  unfold coord
  ring

theorem coord_sep (hμ : 0 < μ) : Separated (coord n μ w cut) := by
  intro t
  have hh := mul_le_mul_of_nonneg_left (Grid.massBelow_mono w cut (Nat.le_succ t))
    (show (0 : ℝ) ≤ n / μ by positivity)
  unfold coord
  rw [Nat.cast_succ]
  linarith

theorem coord_end (hn : 0 < n) (hμ : 0 < μ) (hw : Grid.total w ≤ 2 * μ) :
    coord n μ w cut (n+1) ≤ 4 * n := by
  have hm := mul_le_mul_of_nonneg_left ((Grid.massBelow_le w cut (n+1)).trans hw)
    (show (0 : ℝ) ≤ n / μ by positivity)
  rw [mul_left_comm, div_mul_cancel₀ _ hμ.ne'] at hm
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold coord
  rw [Nat.cast_succ]
  linarith

open Classical in
theorem entire_weight (hn : 0 < n) (hμ : 0 < μ) (c : Cell) :
    (∑ a, if c.Entire (coord n μ w cut) (cut a) then |w a| else 0) ≤ μ * c.width / n := by
  let T := coord n μ w cut
  let S := univ.filter (fun a => c.Entire T (cut a))
  have ht := c.nonneg
  rcases S.eq_empty_or_nonempty with hem | hne
  · rw [← sum_filter]
    change ∑ a ∈ S, |w a| ≤ _
    rw [hem, sum_empty]
    positivity
  obtain ⟨i, hi, hmin⟩ := exists_min_image S cut hne
  obtain ⟨j, hj, hmax⟩ := exists_max_image S cut hne
  let l := cut i
  let r := cut j + 1
  have hl : c.lo ≤ T l := (mem_filter.mp hi).2.1
  have hr : T r < c.lo + c.width := (mem_filter.mp hj).2.2
  have hlr : l ≤ r := (hmin j hj).trans (Nat.le_succ _)
  have he : (∑ a, if c.Entire T (cut a) then |w a| else 0) ≤
      Grid.massBelow w cut r - Grid.massBelow w cut l := by
    unfold Grid.massBelow
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro a _
    by_cases h : c.Entire T (cut a)
    · have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
      have h₁ : cut a < r := Nat.lt_succ_of_le (hmax _ ha)
      have h₂ : l ≤ cut a := hmin _ ha
      simp [h, h₁, not_lt.mpr h₂]
    · rw [if_neg h]
      by_cases h₁ : cut a < l
      · simp [h₁, h₁.trans_le hlr]
      · rw [if_neg h₁, sub_zero]
        split <;> first | exact abs_nonneg _ | exact le_rfl
  have hc : n / μ * (Grid.massBelow w cut r - Grid.massBelow w cut l) ≤ c.width := by
    have hh := increment n μ w cut (l := l) (r := r)
    have hle : (l : ℝ) ≤ r := Nat.cast_le.mpr hlr
    change _ = T r - T l at hh
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hμ, mul_comm, mul_comm c.width] at hc
  exact he.trans ((le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr hc)

end Coordinate

variable {T : ℕ → ℝ} {z a : ℕ} {c : Cell}

theorem tests (ht : Separated T) (hc : c.Contains (T z)) :
    (T a < c.lo → a < z) ∧ (a < z → T (a+1) < c.lo + c.width) :=
  ⟨fun h => ht.strict.lt_iff_lt.mp (h.trans_le hc.1),
   fun h => (ht.strict.monotone h).trans_lt hc.2⟩

def Certified (T : ℕ → ℝ) (l r : Cell) (a : ℕ) :=
  l.lo + l.width ≤ T (a+1) ∧ T a < r.lo

theorem certified_sound {l r : Cell} {L U : ℕ} (ht : Separated T)
    (hl : l.Contains (T L)) (hr : r.Contains (T (U+1))) (h : Certified T l r a) :
    L ≤ a ∧ a ≤ U :=
  ⟨le_of_not_gt fun ha => ((tests ht hl).2 ha).not_ge h.1,
    Nat.le_of_lt_succ ((tests ht hr).1 h.2)⟩

theorem failure {l r : Cell} {L U : ℕ} (ht : Separated T)
    (hl : l.Contains (T L)) (hr : r.Contains (T (U+1))) (ha : L ≤ a ∧ a ≤ U)
    (h : ¬ Certified T l r a) : l.Entire T a ∨ r.Entire T a := by
  by_cases hh : l.lo + l.width ≤ T (a+1)
  · exact Or.inr ⟨le_of_not_gt fun h' => h ⟨hh, h'⟩, (tests ht hr).2 (Nat.lt_succ_of_le ha.2)⟩
  · exact Or.inl ⟨hl.1.trans (ht.strict.monotone ha.1), lt_of_not_ge hh⟩

theorem rounded_wrong (ht : Separated T) (hc : c.Contains (T z))
    (h : ¬ (z ≤ a ↔ c.lo ≤ T a)) : c.Entire T a := by
  have ha : a < z := lt_of_not_ge fun h' => h (iff_of_true h'
    (hc.1.trans (ht.strict.monotone h')))
  exact ⟨le_of_not_gt (fun h' => h (iff_of_false ha.not_ge h'.not_ge)), (tests ht hc).2 ha⟩

open Classical

variable {A J : Type} [Fintype A] [Fintype J] {n P D : ℕ} {μ g q : ℝ}
  (w : A → ℝ) (cut : A → ℕ)

theorem covered_weight (hn : 0 < n) (hμ : 0 < μ) {b : ℝ} (hb : 0 ≤ b)
    (c : Cell) (hc : 1 < c.width → c.width ≤ b) :
    (∑ a, if c.Entire (coord n μ w cut) (cut a) then |w a| else 0) ≤ μ * b / n := by
  by_cases hw : 1 < c.width
  · exact (entire_weight n μ w cut hn hμ c).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc hw) hμ.le) (Nat.cast_nonneg _))
  · have hf (a) : ¬ c.Entire (coord n μ w cut) (cut a) :=
      fun h => hw (h.wide (coord_sep n μ w cut hμ))
    simp only [if_neg (hf _), sum_const_zero]
    positivity

theorem lost_weight (hn : 0 < n) (hμ : 0 < μ) (hg : 0 ≤ g) (hq : 1 ≤ q) (hP : P ≤ D)
    {l r : Cell} {L U : ℕ} (hl : l.Contains (coord n μ w cut L))
    (hr : r.Contains (coord n μ w cut (U+1)))
    (hlw : l.width ≤ max 1 (g / q ^ D)) (hrw : r.width ≤ max 1 (g / q ^ D)) :
    (∑ a, if (L ≤ cut a ∧ cut a ≤ U) ∧ ¬ Certified (coord n μ w cut) l r (cut a)
      then |w a| else 0) ≤ 2 * μ * g / (n * q ^ P) := by
  have hq' := zero_lt_one.trans_le hq
  have he (c : Cell) (hc : c.width ≤ max 1 (g / q ^ D)) :=
    covered_weight w cut hn hμ (show 0 ≤ g / q ^ P by positivity) c (fun hw =>
      ((le_max_iff.mp hc).resolve_left hw.not_ge).trans
        (div_le_div_of_nonneg_left hg (by positivity) (pow_le_pow_right₀ hq hP)))
  have ht := add_le_add (he l hlw) (he r hrw)
  rw [← sum_add_distrib] at ht
  refine le_trans (sum_le_sum ?_) (ht.trans_eq (by ring))
  intro i _
  split
  · rename_i h
    rcases failure (coord_sep n μ w cut hμ) hl hr h.1 h.2 with hh | hh
    · rw [if_pos hh]; apply le_add_of_nonneg_right; split <;> simp [abs_nonneg]
    · rw [if_pos hh]; apply le_add_of_nonneg_left; split <;> simp [abs_nonneg]
  · split_ifs <;> positivity

/-- A nonunit final cell is either a stopped crowded cell or obtained
by the uniform refinement of a cell containing at most D^4 marks. -/
def Final (D : ℕ) (g q : ℝ) (m : ℕ) (c : Cell) : Prop :=
  1 < c.width →
    (D ^ 4 < m ∧ c.width * q * (m : ℝ) ^ (D-1) ≤ g) ∨
    (m ≤ D ^ 4 ∧ c.width * q * ((D : ℝ) ^ 4) ^ D ≤ g)

theorem Final.weighted {m : ℕ} (h : Final D g q m c) (hP : P ≤ D) (hm : 0 < m)
    (hq : 0 ≤ q) (hc : 1 < c.width) :
    c.width * q * (m : ℝ) ^ (P-1) ≤ g := by
  have he := mul_nonneg c.nonneg hq
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases h hc with ⟨_, hx⟩ | ⟨ha, hx⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm' (by omega)) he).trans hx
  · have ha' : (m : ℝ) ≤ (D : ℝ) ^ 4 := by exact_mod_cast ha
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hm' (show P-1 ≤ D by omega)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ha' _)) he).trans hx

theorem Final.physical {m : ℕ} (h : Final D g q m c) (hD : 2 ≤ D) (hq : 0 < q)
    (hg : g / q ≤ (2 : ℝ) ^ (D-2)) : c.width ≤ 1 := by
  have h2 : (2 : ℝ) ≤ (D : ℝ)^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ D by exact_mod_cast hD) 4
    linarith
  by_contra! hw
  have he : g < c.width * q * (2 : ℝ) ^ (D-2) := by
    rw [div_le_iff₀ hq] at hg
    have ha := mul_lt_mul_of_pos_right hw (show 0 < q * (2 : ℝ) ^ (D-2) by positivity)
    linarith
  rcases h hw with ⟨hm, hx⟩ | ⟨_, hx⟩
  · have hb : (2 : ℝ) ≤ m := h2.trans (by exact_mod_cast hm.le)
    exact he.not_ge ((mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show D-2 ≤ D-1 by omega)).trans
        (pow_le_pow_left₀ (by norm_num) hb _)) (mul_nonneg c.nonneg hq.le)).trans hx)
  · exact he.not_ge ((mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show D-2 ≤ D by omega)).trans
        (pow_le_pow_left₀ (by norm_num) h2 _)) (mul_nonneg c.nonneg hq.le)).trans hx)

section Counts
omit [Fintype J]

variable (s : Finset J) (cells : J → Cell)

def multiplicity (i : J) := (s.filter fun j => cells j = cells i).card

def ambiguity (T : ℕ → ℝ) (a : ℕ) := (s.filter fun j => (cells j).Entire T a).card

/-- Distinct final cells have disjoint half-open interiors, including
when several marks coincide. -/
def Partitioned : Prop := ∀ i ∈ s, ∀ j ∈ s,
  cells i = cells j ∨ (cells i).lo + (cells i).width ≤ (cells j).lo ∨
    (cells j).lo + (cells j).width ≤ (cells i).lo

theorem ambiguity_eq (ht : Separated T) (hp : Partitioned s cells) {i : J} (hi : i ∈ s)
    (hc : (cells i).Entire T a) :
    ambiguity s cells T a = multiplicity s cells i := by
  apply congrArg Finset.card
  ext j
  rw [mem_filter, mem_filter]
  refine and_congr_right fun hj => ⟨?_, fun he => he ▸ hc⟩
  intro hh
  rcases hp i hi j hj with he | he | he
  · exact he.symm
  · linarith [hc.2, hh.1, ht a]
  · linarith [hh.2, hc.1, ht a]

theorem distribute (ht : Separated T) (hp : Partitioned s cells) (hP : 0 < P) (a : ℕ) :
    (ambiguity s cells T a : ℝ) ^ P =
      ∑ i ∈ s, if (cells i).Entire T a then (multiplicity s cells i : ℝ) ^ (P-1) else 0 := by
  rw [← sum_filter]
  have he : (∑ i ∈ s with (cells i).Entire T a, (multiplicity s cells i : ℝ) ^ (P-1)) =
      ∑ _ ∈ s.filter (fun i => (cells i).Entire T a), (ambiguity s cells T a : ℝ) ^ (P-1) :=
    sum_congr rfl fun i hi => by
      rw [ambiguity_eq s cells ht hp (mem_filter.mp hi).1 (mem_filter.mp hi).2]
  rw [he, sum_const, nsmul_eq_mul, mul_comm]
  change _ = _ * (ambiguity s cells T a : ℝ)
  rw [← pow_succ, Nat.sub_add_cancel hP]

theorem ambiguity_weight (hn : 0 < n) (hμ : 0 < μ) (hg : 0 ≤ g)
    (hq : 0 < q) (hs : (s.card : ℝ) ≤ q) (hP : 0 < P) (hd : P ≤ D)
    (hp : Partitioned s cells)
    (hf : ∀ i ∈ s, Final D g q (multiplicity s cells i) (cells i)) :
    ∑ a, |w a| * (ambiguity s cells (coord n μ w cut) (cut a) : ℝ) ^ P ≤ μ * g / n := by
  let T := coord n μ w cut
  have ht := coord_sep n μ w cut hμ
  simp only [distribute s cells ht hp hP, mul_sum]
  rw [sum_comm]
  have hcell (i) (hi : i ∈ s) :
      ∑ a, |w a| * (if (cells i).Entire T (cut a)
        then (multiplicity s cells i : ℝ) ^ (P-1) else 0) ≤ μ * g / n / q := by
    let m : ℝ := multiplicity s cells i
    have hm : 0 < multiplicity s cells i := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
    have hm' : 0 < m := Nat.cast_pos.mpr hm
    have he := covered_weight w cut hn hμ
      (show 0 ≤ g / (q * m ^ (P-1)) by positivity) (cells i) (fun hw =>
        (le_div_iff₀ (by positivity)).mpr (by
          rw [← mul_assoc]; exact (hf i hi).weighted hd hm hq.le hw))
    have hh := mul_le_mul_of_nonneg_right he (pow_nonneg hm'.le (P-1))
    rw [sum_mul] at hh
    refine le_trans (sum_le_sum ?_) (hh.trans_eq (by field_simp))
    intro a _
    unfold T m
    split_ifs <;> simp
  refine le_trans (sum_le_sum hcell) ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ μ * g / n / q)).trans_eq
    (mul_div_cancel₀ _ hq.ne')

end Counts

/-- Replacing each mark by its final cell's left endpoint changes
the recovered rank by at most one step per ambiguous comparison. -/
theorem rank_error (B : Marks.Block) {Q : ℕ} (hQ : 0 < Q) (ha : B.lo ≤ a ∧ a ≤ B.hi)
    (ht : Separated T) (cells : ℕ → Cell)
    (hc : ∀ i ∈ range (Q-1), (cells i).Contains (T (B.mark Q (i+1)))) :
    let U := ∑ i ∈ range (Q-1), if (cells i).lo ≤ T a then (1 : ℝ) else 0
    |(B.origin : ℝ) + U * B.width / Q - (B.rank a : ℝ)| ≤
      (1 + (ambiguity (range (Q-1)) cells T a : ℝ)) * B.width / Q := by
  intro U
  have hh : |U - ((B.count Q a - 1 : ℕ) : ℝ)| ≤
      (ambiguity (range (Q-1)) cells T a : ℝ) := by
    rw [← Rounding.internal_marks B hQ ha]
    unfold U ambiguity
    rw [← sum_sub_distrib, ← sum_boole]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
    intro i hi
    by_cases h : B.mark Q (i+1) ≤ a ↔ (cells i).lo ≤ T a
    · simp [h]; split <;> simp
    · rw [if_pos (rounded_wrong ht (hc i hi) h)]
      split_ifs <;> norm_num
  have hz : (0 : ℝ) ≤ (B.width : ℝ) / Q := by positivity
  apply (abs_sub_le _ (B.estimate Q a) _).trans
  apply (add_le_add (b := _) (c := _) (d := _) le_rfl (B.estimate_error hQ ha).le).trans
  rw [Marks.Block.estimate, add_sub_add_left_eq_sub, ← sub_div, ← sub_mul, mul_div_assoc,
    abs_mul, abs_of_nonneg hz]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hh hz) _).trans_eq (by ring)

end
end IntervalSums.Anchor
