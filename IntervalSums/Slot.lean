/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Rounding
public import IntervalSums.RankData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From block marks to the full evaluation

A slot specifies one correction, with one candidate block for each argument
it uses. The endpoint tests enforce membership and the internal tests compute
`Full.read`. The summation step needs the combinatorial property that each
retained correction has a unique matching slot at its required distance.
-/

namespace IntervalSums.Rounding

open Finset
noncomputable section

/-- Count exactly the internal thresholds reached by a cut in a block.
The range is empty at resolution one. -/
theorem internal_marks (C : Marks.Block) {q t : ℕ} (hq : 0 < q)
    (ht : C.lo ≤ t ∧ t ≤ C.hi) :
    (∑ ν ∈ range (q-1), if C.mark q (ν+1) ≤ t then (1 : ℝ) else 0) =
      ((C.count q t - 1 : ℕ) : ℝ) := by
  let b := q * (C.rank t - C.origin) / C.width
  have hb : b < q := C.bucket_lt hq ht
  have eq : (range (q-1)).filter (fun ν => C.mark q (ν+1) ≤ t) = range b := by
    ext ν
    rw [mem_filter, mem_range, mem_range, C.mark_le_iff hq ht,
      ← Nat.le_div_iff_mul_le C.width_pos]
    change ν < q-1 ∧ ν+1 ≤ b ↔ ν < b
    omega
  rw [← sum_filter, eq, sum_const, card_range, nsmul_eq_mul, mul_one, C.count_eq hq ht,
    Nat.add_sub_cancel]

namespace Meeting

variable {D : Type*} [Fintype D] (B : Meeting) (n : ℕ) (w : D → ℝ)
  (cuts : Fin 3 → D → ℕ) (R : ℕ) (p : Fin 96) (d : D) (i : Fin 3)

/-- Exact endpoint tests recognize membership, including at the first and
last physical cuts of a block. -/
theorem membership (C : Marks.Block) (hq : 0 < B.q)
    (hm : B.mark p i = C.mark B.q) :
    B.hit n w cuts R p d false i 0 ∧ ¬ B.hit n w cuts R p d false i B.q ↔
      C.lo ≤ cuts i d ∧ cuts i d ≤ C.hi := by
  simp only [hit, Bool.false_eq_true, if_false, hm, C.mark_zero hq, C.mark_last hq]
  omega

theorem rank_read (C : Marks.Block) (z : Slot) (h : ℕ) (hq : 0 < B.q)
    (hm : B.mark p i = C.mark B.q) (hw : C.width = 2^h)
    (ho : z.origin i = C.origin) (hS : z.S = C.width)
    (ht : C.lo ≤ cuts i d ∧ cuts i d ≤ C.hi)
    (hbase : C.origin = Full.origin h (C.rank (cuts i d))) :
    B.rank n w cuts R p d z false i = Full.read h B.q (C.rank (cuts i d)) := by
  rw [Full.read_eq_estimate C ht hq hw hbase]
  simp only [rank, hit, Bool.false_eq_true, if_false, hm, ho, hS,
    internal_marks C hq ht, Marks.Block.estimate]
  ring

end Meeting

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
  (L : Levels I H) (X : RankData n H)

/-- Rows 0, 1 and 2 correspond to `a`, the distinguished cut, and `b`. -/
def physical (i : Fin 3) (d : D) : Fin (n+1) :=
  let z := P.addr d
  if i = 0 then (P.query z.index).a else if i = 1 then z.cut else (P.query z.index).b

def cuts (i : Fin 3) (d : D) : ℕ :=
  let z := P.addr d
  if i = 0 then (P.query z.index).a.val else
  if i = 1 then z.cut.val else (P.query z.index).b.val

theorem physical_val (i : Fin 3) (d : D) : (physical P i d).val = cuts P i d := by
  by_cases h : i = 0
  · simp [physical, cuts, h]
  · by_cases j : i = 1 <;> simp [physical, cuts, h, j]

def leftRank (d : D) (a : Part) : ℕ :=
  if a = .right then X.center P d else X.r (P.query (P.addr d).index).a

def rightRank (d : D) (a : Part) : ℕ :=
  if a = .left then X.center P d else X.r (P.query (P.addr d).index).b

def near (d : D) (a : Part) : Prop :=
  let h := RankData.level P L d
  X.center P d / 2^h ≤ leftRank P X d a / 2^h + 1 ∧
    rightRank P X d a / 2^h ≤ X.center P d / 2^h + 1

def distance (d : D) (a : Part) : ℕ :=
  let h := RankData.level P L d
  Shift.meeting (leftRank P X d a / 2^h) (X.center P d / 2^h)
    (rightRank P X d a / 2^h) (H+1-h)

def target (m : ℕ) (d : D) (a : Part) : ℝ :=
  let z := P.addr d
  let j := P.query z.index
  Full.part z.score a m H (RankData.level P L d) (L.scale z.index)
    (X.r j.a) (X.r z.cut) (X.r j.b)

/-- The blocks agree with the checked ranks on their physical intervals,
and provide the marks and origins used by each active argument. -/
structure Placed (m k : ℕ) (d : D) (B : Meeting) (p : Fin 96) (z : Slot)
    (C : Fin 3 → Marks.Block) : Prop where
  score : z.score = (P.addr d).score
  scale : z.scale = L.scale (P.addr d).index
  resolution : B.q = Full.resolution m k
  marks : ∀ i, z.uses i → B.mark p i = (C i).mark B.q
  width : ∀ i, z.uses i → (C i).width = 2 ^ RankData.level P L d
  origin : ∀ i, z.uses i → z.origin i = (C i).origin
  length : ∀ i, z.uses i → z.S = (C i).width
  agreement : ∀ i, z.uses i → (C i).lo ≤ cuts P i d → cuts P i d ≤ (C i).hi →
    (C i).rank (cuts P i d) = X.r (physical P i d)
  aligned : ∀ i, z.uses i → (C i).lo ≤ cuts P i d → cuts P i d ≤ (C i).hi →
    (C i).origin = Full.origin (RankData.level P L d) ((C i).rank (cuts P i d))

def Matches (d : D) (z : Slot) (C : Fin 3 → Marks.Block) : Prop :=
  z.active ∧ ∀ i, z.uses i → (C i).lo ≤ cuts P i d ∧ cuts P i d ≤ (C i).hi

section Single

variable {P L X} [Fintype D] {m k : ℕ} {d : D} {B : Meeting} {p : Fin 96} {z : Slot}
  {C : Fin 3 → Marks.Block} (w : D → ℝ) (R : ℕ)

omit [Fintype D] in
theorem Placed.positive (hp : Placed P L X m k d B p z C) : 0 < B.q := by
  rw [hp.resolution]
  unfold Full.resolution
  positivity

theorem accept_iff (hp : z.active → Placed P L X m k d B p z C) :
    B.accept n w (cuts P) R p d z false ↔ Matches P d z C := by
  constructor
  · rintro ⟨ha, hit⟩
    exact ⟨ha, fun i hi => (B.membership _ _ _ _ _ _ _ (C i)
      (hp ha).positive ((hp ha).marks i hi)).mp (hit i hi)⟩
  · rintro ⟨ha, inside⟩
    exact ⟨ha, fun i hi => (B.membership _ _ _ _ _ _ _ (C i)
      (hp ha).positive ((hp ha).marks i hi)).mpr (inside i hi)⟩

theorem inactive_zero (hp : z.active → Placed P L X m k d B p z C)
    (hf : ¬ Matches P d z C) :
    B.eval n w (cuts P) R p d z false = 0 :=
  if_neg (fun ha => hf ((accept_iff w R hp).mp ha))

theorem matched_read (hp : Placed P L X m k d B p z C)
    (hm : Matches P d z C) (i : Fin 3) (hi : z.uses i) :
    B.rank n w (cuts P) R p d z false i =
      Full.read (RankData.level P L d) (Full.resolution m k) (X.r (physical P i d)) := by
  obtain ⟨hl, hr⟩ := hm.2 i hi
  rw [B.rank_read n w (cuts P) R p d i (C i) z _ hp.positive (hp.marks i hi)
    (hp.width i hi) (hp.origin i hi) (hp.length i hi) ⟨hl, hr⟩ (hp.aligned i hi hl hr),
    hp.agreement i hi hl hr, hp.resolution]

/-- For a one-sided correction the unused rank may be replaced by the center.
Each argument that does matter is read from the matching block. -/
theorem matched_meeting (hp : Placed P L X m k d B p z C)
    (hm : Matches P d z C) (hcap : k < Full.cap m) (hk : k = distance P L X d z.part) :
    B.eval n w (cuts P) R p d z false =
      Full.atMeeting (P.addr d).score z.part m H (RankData.level P L d)
        (L.scale (P.addr d).index) (leftRank P X d z.part) (X.center P d)
        (rightRank P X d z.part) := by
  have ha := (accept_iff w R (fun _ => hp)).mpr hm
  have hmid := matched_read w R hp hm 1 (by
    unfold Slot.uses
    cases z.part <;> decide)
  have hl (h : z.part ≠ .right) := matched_read w R hp hm 0 (by
    unfold Slot.uses
    cases hv : z.part <;> first | decide | exact (h hv).elim)
  have hr (h : z.part ≠ .left) := matched_read w R hp hm 2 (by
    unfold Slot.uses
    cases hv : z.part <;> first | decide | exact (h hv).elim)
  unfold Meeting.eval Full.atMeeting
  rw [if_pos ha]
  dsimp only
  unfold distance at hk
  dsimp only at hk
  rw [← hk, if_pos hcap]
  unfold Meeting.raw
  dsimp only
  rw [hp.score, hp.scale, hmid]
  cases he : z.part with
  | left =>
    rw [hl (by rw [he]; decide)]
    simp [Score.correction, leftRank, physical, RankData.center]
  | right =>
    rw [hr (by rw [he]; decide)]
    simp [Score.correction, rightRank, physical, RankData.center]
  | joint =>
    rw [hl (by rw [he]; decide), hr (by rw [he]; decide)]
    simp [leftRank, rightRank, physical, RankData.center]

theorem matched_target (hp : Placed P L X m k d B p z C)
    (hm : Matches P d z C) (hcap : k < Full.cap m)
    (hnear : near P L X d z.part) (hk : k = distance P L X d z.part) :
    B.eval n w (cuts P) R p d z false = target P L X m d z.part := by
  rw [matched_meeting w R hp hm hcap hk]
  unfold target Full.part
  dsimp only
  symm
  apply if_pos
  exact hnear

omit [Fintype D] in
theorem target_zero (a : Part)
    (hf : ¬ (near P L X d a ∧ distance P L X d a < Full.cap m)) :
    target P L X m d a = 0 := by
  unfold target Full.part
  dsimp only
  by_cases hnear : near P L X d a
  · have hk : ¬ distance P L X d a < Full.cap m := fun h => hf ⟨hnear, h⟩
    simp only [near, leftRank, rightRank, RankData.center] at hnear
    rw [if_pos hnear]
    unfold Full.atMeeting
    dsimp only
    apply if_neg
    exact hk
  · apply if_neg
    exact hnear

end Single

/-- A common set of meetings and candidate blocks. Slot activation, scales
and score functions may depend on the address. Block lists do not. -/
structure Layout (M D : Type) where
  slices : ℕ → ℕ → Slice M
  slots : ℕ → ℕ → M → Fin 96 → D → Slot
  blocks : ℕ → ℕ → M → Fin 96 → Fin 3 → Marks.Block

namespace Layout

variable {M : Type} (Y : Layout M D)

def base (d : D) : ℝ := (P.addr d).score.eval 1 1

def occurs (d : D) (a : Part) (k : ℕ) (u : M) (p : Fin 96) : Prop :=
  let h := RankData.level P L d
  let z := Y.slots h k u p d
  z.part = a ∧ Matches P d z (Y.blocks h k u p)

/-- The combinatorial requirements for a layout. Inactive slots may contain
dummy blocks. The last three fields concern exact membership of physical
cuts only, independently of any evaluation or error estimate. -/
structure Correct (m : ℕ) : Prop where
  valid : ∀ h < H+1, ∀ k < Full.cap m, (Y.slices h k).Valid n
  placed : ∀ d k, k < Full.cap m → ∀ u ∈ (Y.slices (RankData.level P L d) k).active,
    ∀ p, let h := RankData.level P L d
         let z := Y.slots h k u p d
         z.active → Placed P L X m k d ((Y.slices h k).data u) p z (Y.blocks h k u p)
  location : ∀ d a k, k < Full.cap m → ∀ u ∈ (Y.slices (RankData.level P L d) k).active,
    ∀ p, Y.occurs P L d a k u p → near P L X d a ∧ k = distance P L X d a
  cover : ∀ d a, near P L X d a → distance P L X d a < Full.cap m →
    ∃ u ∈ (Y.slices (RankData.level P L d) (distance P L X d a)).active,
      ∃ p, Y.occurs P L d a (distance P L X d a) u p
  unique : ∀ d a k, k < Full.cap m → ∀ u ∈ (Y.slices (RankData.level P L d) k).active,
    ∀ v ∈ (Y.slices (RankData.level P L d) k).active, ∀ p q,
    Y.occurs P L d a k u p → Y.occurs P L d a k v q → u = v ∧ p = q

variable [Fintype D]

/-- The two evaluations differ only in how they test the same actual marks. -/
def value (m : ℕ) (w : D → ℝ) (b : Bool) : D → ℝ :=
  evaluation Y.slices (Full.cap m) n (2^m) (RankData.level P L) w (cuts P)
    Y.slots (base P) b

/-- Contribution of one tagged slot to the fixed part `a`. -/
def term (m : ℕ) (w : D → ℝ) (d : D) (a : Part) (k : ℕ) (u : M) (p : Fin 96) : ℝ :=
  let h := RankData.level P L d
  let z := Y.slots h k u p d
  if z.part = a then
    ((Y.slices h k).data u).eval n (atHeight w (RankData.level P L) h) (cuts P)
      (cells (2^m) k) p d z false
  else 0

variable {P L X Y} {m : ℕ} (hy : Y.Correct P L X m) (w : D → ℝ)

include hy

theorem term_zero {d : D} {a : Part} {k : ℕ} {u : M} {p : Fin 96}
    (hk : k < Full.cap m) (hu : u ∈ (Y.slices (RankData.level P L d) k).active)
    (hf : ¬ Y.occurs P L d a k u p) :
    Y.term P L m w d a k u p = 0 := by
  unfold term
  dsimp only
  split
  · rename_i h
    exact inactive_zero _ _ (hy.placed d k hk u hu p) (fun hm => hf ⟨h, hm⟩)
  · rfl

theorem term_target {d : D} {a : Part} {k : ℕ} {u : M} {p : Fin 96}
    (hk : k < Full.cap m) (hu : u ∈ (Y.slices (RankData.level P L d) k).active)
    (hm : Y.occurs P L d a k u p) :
    Y.term P L m w d a k u p = target P L X m d a := by
  obtain ⟨hn, he⟩ := hy.location d a k hk u hu p hm
  obtain ⟨ha, hm'⟩ := hm
  unfold term
  dsimp only
  rw [if_pos ha]
  subst a
  exact matched_target _ _ (hy.placed d k hk u hu p hm'.1) hm' hk hn he

/-- The sum over all meetings and slots for a single part is exactly the
corresponding retained correction, or zero when that part is discarded. -/
theorem sum_part (d : D) (a : Part) :
    (∑ k ∈ range (Full.cap m), ∑ u ∈ (Y.slices (RankData.level P L d) k).active,
      ∑ p, Y.term P L m w d a k u p) = target P L X m d a := by
  let k₀ := distance P L X d a
  by_cases retain : near P L X d a ∧ k₀ < Full.cap m
  · obtain ⟨u₀, hu₀, p₀, hm₀⟩ := hy.cover d a retain.1 retain.2
    rw [sum_eq_single_of_mem k₀ (mem_range.mpr retain.2)]
    · rw [sum_eq_single_of_mem u₀ hu₀]
      · rw [sum_eq_single_of_mem p₀ (mem_univ p₀)]
        · exact term_target hy w retain.2 hu₀ hm₀
        · intro p _ hne
          exact term_zero hy w retain.2 hu₀ fun hm =>
            hne (hy.unique d a k₀ retain.2 u₀ hu₀ u₀ hu₀ p p₀ hm hm₀).2
      · intro u hu hne
        exact sum_eq_zero fun p _ => term_zero hy w retain.2 hu fun hm =>
          hne (hy.unique d a k₀ retain.2 u hu u₀ hu₀ p p₀ hm hm₀).1
    · intro k hk hne
      have h := mem_range.mp hk
      exact sum_eq_zero fun u hu => sum_eq_zero fun p _ =>
        term_zero hy w h hu fun hm => hne (hy.location d a k h u hu p hm).2
  · rw [target_zero a retain]
    apply sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro p _
    apply term_zero hy w h hu
    intro hm
    obtain ⟨hn, he⟩ := hy.location d a k h u hu p hm
    exact retain ⟨hn, (he ▸ h : distance P L X d a < Full.cap m)⟩

/-- The actual unrounded test sum coincides with the three full corrections
read directly from the checked ranks. -/
theorem value_exact (d : D) : Y.value P L m w false d = X.full P L m d := by
  let h := RankData.level P L d
  let f (k : ℕ) (u : M) (p : Fin 96) :=
    ((Y.slices h k).data u).eval n (atHeight w (RankData.level P L) h) (cuts P)
      (cells (2^m) k) p d (Y.slots h k u p d) false
  have split (k : ℕ) (u : M) (p : Fin 96) :
      f k u p = Y.term P L m w d .left k u p + Y.term P L m w d .right k u p +
        Y.term P L m w d .joint k u p := by
    cases he : (Y.slots h k u p d).part <;>
      simp [term, f, ← show h = RankData.level P L d from rfl, he]
  change base P d + (∑ k ∈ range (Full.cap m), ∑ u ∈ (Y.slices h k).active,
    ∑ p, f k u p) = _
  simp only [split, sum_add_distrib]
  unfold h
  rw [sum_part hy w d .left, sum_part hy w d .right, sum_part hy w d .joint]
  simp only [base, target, RankData.full, Full.value, add_assoc]

/-- Weighted error after rounding the actual meeting lists. -/
theorem rounded_dist (hn : 0 < n) :
    (∑ d, |w d| * |X.full P L m d - Y.value P L m w true d|) ≤
      57600 / 2^m * mass w := by
  simp_rw [← value_exact hy w]
  exact evaluation_bound Y.slices (Full.cap m) hn (by positivity : 0 < (2:ℝ)^m)
    (height := RankData.level P L) (H := H + 1)
    (fun d => Nat.lt_succ_of_le (L.height_le _)) hy.valid w (cuts P) Y.slots (base P)

/-- Combine the numerical, meeting and position errors for one word. -/
theorem sandwich (hn : 0 < n) (c : Fin n → A → ℝ) (x : Word n A) (ε : ℝ)
    (numerical : ∀ d, |P.value x d - X.checked P L d| ≤ 3 * ε / 16) :
    |P.payoff c w x - objective c w x (Y.value P L m w true)| ≤
      X.penalty P L w m + (3 * ε / 16 + 57600 / 2^m) * mass w :=
  objective_sandwich c w x (P.value x) (X.checked P L) (X.full P L m)
    (Y.value P L m w true) H (Full.cap m) (RankData.level P L) (X.center P) (2^m) ε
    numerical (X.full_dist P L m) (rounded_dist hy w hn)

end Layout
end
end IntervalSums.Rounding
