/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RankData
public import IntervalSums.Rounding
public import Mathlib.Data.Finset.Max

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical blocks and meeting intervals

The preimage of a dyadic rank interval is a consecutive interval of physical
cuts, possibly empty. We retain only occupied intervals. At any distance,
an occupied block lies inside its unique occupied ancestor. Meeting lists
can therefore be built from all requested descendants at once.
-/

namespace IntervalSums.RankData

open Finset
noncomputable section

variable {n H : ℕ} (X : RankData n H) {h i j k : ℕ}

def index (h : ℕ) (t : Fin (n+1)) : ℕ := X.r t / 2^h

def occupied (h : ℕ) : Finset ℕ := univ.image (X.index h)

theorem index_mem (h : ℕ) (t : Fin (n+1)) : X.index h t ∈ X.occupied h :=
  mem_image_of_mem _ (mem_univ t)

theorem index_mono (h : ℕ) : Monotone (X.index h) :=
  fun _ _ ht => Nat.div_le_div_right (X.mono ht)

theorem index_add (h k : ℕ) (t : Fin (n+1)) :
    X.index (h+k) t = X.index h t / 2^k := by
  rw [index, index, Nat.pow_add, Nat.div_div_eq_div_mul]

theorem ancestor_mem (hi : i ∈ X.occupied h) (k : ℕ) :
    i / 2^k ∈ X.occupied (h+k) := by
  obtain ⟨t, _, rfl⟩ := mem_image.mp hi
  rw [← X.index_add]
  exact X.index_mem _ _

private def fiber (h i : ℕ) : Finset (Fin (n+1)) :=
  univ.filter (fun t => X.index h t = i)

private theorem fiber_mem {t : Fin (n+1)} :
    t ∈ X.fiber h i ↔ X.index h t = i := by simp [fiber]

private theorem fiber_nonempty (hi : i ∈ X.occupied h) : (X.fiber h i).Nonempty := by
  obtain ⟨t, _, ht⟩ := mem_image.mp hi
  exact ⟨t, (X.fiber_mem).mpr ht⟩

private theorem fiber_interval (hs : (X.fiber h i).Nonempty) (t : Fin (n+1)) :
    (X.fiber h i).min' hs ≤ t ∧ t ≤ (X.fiber h i).max' hs ↔ X.index h t = i := by
  constructor
  · intro ht
    have hl := X.index_mono h ht.1
    have hu := X.index_mono h ht.2
    rw [X.fiber_mem.mp (min'_mem _ hs)] at hl
    rw [X.fiber_mem.mp (max'_mem _ hs)] at hu
    exact le_antisymm hu hl
  · intro ht
    have hm := X.fiber_mem.mpr ht
    exact ⟨min'_le _ _ hm, le_max' _ _ hm⟩

private def rankAt (t : ℕ) := if ht : t < n+1 then X.r ⟨t, ht⟩ else 0

private theorem rankAt_fin (t : Fin (n+1)) : X.rankAt t.val = X.r t := by
  rw [rankAt, dif_pos t.isLt]

private def nonemptyBlock (hs : (X.fiber h i).Nonempty) : Marks.Block where
  rank := X.rankAt
  lo := ((X.fiber h i).min' hs).val
  hi := ((X.fiber h i).max' hs).val
  origin := i * 2^h
  width := 2^h
  nonempty := Fin.le_def.mp (min'_le_max' _ hs)
  mono := by
    intro t u _ htu hu
    have hu' := hu.trans_lt ((X.fiber h i).max' hs).isLt
    rw [rankAt, rankAt, dif_pos (htu.trans_lt hu'), dif_pos hu']
    exact X.mono (Fin.le_def.mpr htu)
  bounds := by
    intro t htl htu
    let s : Fin (n+1) := ⟨t, htu.trans_lt ((X.fiber h i).max' hs).isLt⟩
    have hs' : X.index h s = i :=
      (X.fiber_interval hs s).mp ⟨Fin.le_def.mpr htl, Fin.le_def.mpr htu⟩
    change i * 2^h ≤ X.rankAt s.val ∧ X.rankAt s.val < i * 2^h + 2^h
    rw [X.rankAt_fin s, ← hs', index]
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (Nat.two_pow_pos _)⟩

/-- Only indices in `occupied` are used for marks. The default block for an
empty index keeps its rank origin and width but contributes no pattern. -/
def block (h i : ℕ) : Marks.Block :=
  if hi : i ∈ X.occupied h then X.nonemptyBlock (X.fiber_nonempty hi)
  else
    { rank := fun _ => i * 2^h
      lo := 0
      hi := 0
      origin := i * 2^h
      width := 2^h
      nonempty := le_rfl
      mono := fun _ _ _ _ _ => le_rfl
      bounds := fun _ _ _ => ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩ }

theorem block_width (h i : ℕ) : (X.block h i).width = 2^h := by
  unfold block
  split <;> rfl

theorem block_origin (h i : ℕ) : (X.block h i).origin = i * 2^h := by
  unfold block
  split <;> rfl

theorem block_hi (h i : ℕ) : (X.block h i).hi ≤ n := by
  unfold block
  split
  · rename_i hi
    exact Nat.le_of_lt_succ ((X.fiber h i).max' (X.fiber_nonempty hi)).isLt
  · exact Nat.zero_le _

theorem block_rank (hi : i ∈ X.occupied h) (t : Fin (n+1)) :
    (X.block h i).rank t.val = X.r t := by
  rw [block, dif_pos hi]
  exact X.rankAt_fin t

/-- Exact preimage characterization, including repeated ranks. -/
theorem mem_block (hi : i ∈ X.occupied h) (t : Fin (n+1)) :
    (X.block h i).lo ≤ t.val ∧ t.val ≤ (X.block h i).hi ↔ X.index h t = i := by
  rw [block, dif_pos hi]
  exact X.fiber_interval (X.fiber_nonempty hi) t

theorem block_aligned (hi : i ∈ X.occupied h) (t : Fin (n+1))
    (hl : (X.block h i).lo ≤ t.val) (hu : t.val ≤ (X.block h i).hi) :
    (X.block h i).origin = Full.origin h ((X.block h i).rank t.val) := by
  rw [X.block_origin, X.block_rank hi t]
  exact congrArg (· * 2^h) ((X.mem_block hi t).mp ⟨hl, hu⟩).symm

theorem block_nested (hi : i ∈ X.occupied h) (ha : i / 2^k = j) :
    (X.block (h+k) j).lo ≤ (X.block h i).lo ∧ (X.block h i).hi ≤ (X.block (h+k) j).hi := by
  subst j
  have ancestor := X.ancestor_mem hi k
  have inside (t : Fin (n+1)) (hl : (X.block h i).lo ≤ t.val) (hu : t.val ≤ (X.block h i).hi) :
      (X.block (h+k) (i / 2^k)).lo ≤ t.val ∧ t.val ≤ (X.block (h+k) (i / 2^k)).hi := by
    rw [X.mem_block ancestor t, X.index_add, (X.mem_block hi t).mp ⟨hl, hu⟩]
  have hb := (X.block h i).nonempty
  have he := X.block_hi h i
  exact ⟨(inside ⟨_, Nat.lt_succ_of_le (hb.trans he)⟩ le_rfl hb).1,
    (inside ⟨_, Nat.lt_succ_of_le he⟩ hb le_rfl).2⟩

theorem block_lt (hi : i ∈ X.occupied h) (hj : j ∈ X.occupied h) (hij : i < j) :
    (X.block h i).hi < (X.block h j).lo := by
  let t : Fin (n+1) := ⟨(X.block h i).hi, Nat.lt_succ_of_le (X.block_hi _ _)⟩
  let u : Fin (n+1) :=
    ⟨(X.block h j).lo, Nat.lt_succ_of_le ((X.block h j).nonempty.trans (X.block_hi _ _))⟩
  have ht := (X.mem_block hi t).mp ⟨(X.block h i).nonempty, le_rfl⟩
  have hu := (X.mem_block hj u).mp ⟨le_rfl, (X.block h j).nonempty⟩
  by_contra! hle
  have hidx := X.index_mono h (show u ≤ t from hle)
  rw [ht, hu] at hidx
  exact hij.not_ge hidx

theorem block_disjoint (hi : i ∈ X.occupied h) (hj : j ∈ X.occupied h) (hij : i ≠ j) :
    (X.block h i).hi < (X.block h j).lo ∨ (X.block h j).hi < (X.block h i).lo := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact .inl (X.block_lt hi hj hlt)
  · exact .inr (X.block_lt hj hi hgt)

/-- For each meeting, slot and argument, `pick` specifies a candidate
block at height `h`. Only occupied descendants supply actual marks.
Other entries are padded with the position just before the meeting. -/
def slice (h k q : ℕ) (pick : ℕ → Fin 96 → Fin 3 → ℕ) : Rounding.Slice ℕ where
  active := X.occupied (h+k)
  data j :=
    { lo := (X.block (h+k) j).lo
      hi := (X.block (h+k) j).hi
      q := q
      mark := fun p a =>
        let i := pick j p a
        if i ∈ X.occupied h ∧ i / 2^k = j then (X.block h i).mark q
        else fun _ => (X.block (h+k) j).lo }

variable {pick : ℕ → Fin 96 → Fin 3 → ℕ} {q : ℕ} {p : Fin 96} {a : Fin 3}

theorem slice_active (h k q : ℕ) (pick : ℕ → Fin 96 → Fin 3 → ℕ) :
    (X.slice h k q pick).active = X.occupied (h+k) := rfl

theorem slice_mark (hi : pick j p a ∈ X.occupied h) (ha : pick j p a / 2^k = j) :
    ((X.slice h k q pick).data j).mark p a = (X.block h (pick j p a)).mark q := by
  simp only [slice, if_pos (And.intro hi ha)]

/-- In particular, if the cut and meeting indices match, the slot uses
the list for the actual block of that cut. -/
theorem slice_mark_at (t : Fin (n+1)) (hi : pick j p a = X.index h t)
    (hj : X.index (h+k) t = j) :
    ((X.slice h k q pick).data j).mark p a = (X.block h (X.index h t)).mark q := by
  rw [← hi]
  apply X.slice_mark
  · rw [hi]
    exact X.index_mem _ _
  · rw [hi, ← X.index_add]
    exact hj

/-- All occupied meetings at a height are disjoint, and every selected
list remains in its meeting. No assumption on unused slots is needed. -/
theorem slice_valid (h k : ℕ) (hq : 0 < q) (pick : ℕ → Fin 96 → Fin 3 → ℕ) :
    (X.slice h k q pick).Valid n := by
  constructor
  · intro j _
    refine ⟨(X.block (h+k) j).nonempty, X.block_hi _ _, hq, ?_⟩
    intro p a ν _
    simp only [slice]
    split
    · rename_i he
      obtain ⟨hl, hu⟩ := X.block_nested he.1 he.2
      obtain ⟨hm, hm'⟩ := (X.block h (pick j p a)).mark_bounds q ν
      exact ⟨hl.trans hm, hm'.trans (Nat.add_le_add_right hu 1)⟩
    · exact ⟨le_rfl, Nat.le_succ_of_le (X.block (h+k) j).nonempty⟩
  · exact fun _ hi _ hj hij => X.block_disjoint hi hj hij

end
end IntervalSums.RankData
