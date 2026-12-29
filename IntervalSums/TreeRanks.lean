/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Truncation
public import IntervalSums.Full

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rank semantics of a checked tree

A tree can be tested using just the positions of its splits and the gaps
computed from the two child states. Each physical cut then has a unique
rank, read from the left and right turns. The converse construction works
for every admissible shift of every sequence of bounded total contribution.
-/

namespace IntervalSums.Marks.Tree

open Truncation

/-- Structural tests on a tree of height `h` for the physical cuts `[l,u)`.
An empty child is a gap and a nonempty child occupies at least one cut. -/
def Shape : Tree → ℕ → ℕ → ℕ → Prop
  | .gap, _, l, u => l = u
  | .leaf, 0, l, u => l < u
  | .node j L R, h+1, l, u => l < u ∧ l ≤ j ∧ j ≤ u ∧ Shape L h l j ∧ Shape R h j u
  | _, _, _, _ => False

/-- Read the rank of one physical cut from the split tree. -/
def decode : Tree → ℕ → ℕ → ℕ → ℕ
  | .node j L R, h+1, a, t =>
    if t < j then decode L h a t else decode R h (a + 2^h) t
  | _, _, a, _ => a

variable {r s : ℕ → ℕ} {T : Tree} {h l u a : ℕ}

theorem Valid.congr (hv : Valid r T h l u a)
    (he : ∀ t, l ≤ t → t < u → r t = s t) : Valid s T h l u a := by
  induction T generalizing h l u a with
  | gap => exact (show l = u from hv)
  | leaf =>
    cases h with
    | succ h => simp [Valid] at hv
    | zero =>
      rw [Valid] at hv ⊢
      exact ⟨hv.1, fun t hl hu => (he t hl hu).symm.trans (hv.2 t hl hu)⟩
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Valid] at hv
    | succ h =>
      rw [Valid] at hv ⊢
      obtain ⟨hl, hu, hL, hR⟩ := hv
      exact ⟨hl, hu, ihL hL (fun t ht htj => he t ht (by omega)),
        ihR hR (fun t ht htu => he t (by omega) htu)⟩

theorem Shape.valid (hs : Shape T h l u) (a : ℕ) :
    Valid (decode T h a) T h l u a := by
  induction T generalizing h l u a with
  | gap => exact (show l = u from hs)
  | leaf =>
    cases h with
    | succ h => simp [Shape] at hs
    | zero =>
      rw [Shape] at hs
      exact ⟨hs.le, fun _ _ _ => rfl⟩
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Shape] at hs
    | succ h =>
      rw [Shape] at hs
      obtain ⟨_, hl, hu, hL, hR⟩ := hs
      rw [Valid]
      refine ⟨hl, hu, (ihL hL a).congr ?_, (ihR hR (a+2^h)).congr ?_⟩
      · intro t _ htj
        rw [decode, if_pos htj]
      · intro t htj _
        rw [decode, if_neg (not_lt.mpr htj)]

theorem Valid.decode_eq (hv : Valid r T h l u a) {t : ℕ} (ht : l ≤ t) (htu : t < u) :
    decode T h a t = r t := by
  induction T generalizing h l u a with
  | gap =>
    rw [Valid] at hv
    omega
  | leaf =>
    cases h with
    | succ h => simp [Valid] at hv
    | zero =>
      rw [Valid] at hv
      exact (hv.2 _ ht htu).symm
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Valid] at hv
    | succ h =>
      rw [Valid] at hv
      rw [decode]
      split
      · exact ihL hv.2.2.1 ht (by omega)
      · exact ihR hv.2.2.2 (by omega) htu

theorem Valid.mono (hv : Valid r T h l u a) {i j : ℕ}
    (hi : l ≤ i) (hij : i ≤ j) (hj : j < u) : r i ≤ r j := by
  induction T generalizing h l u a with
  | gap =>
    rw [Valid] at hv
    omega
  | leaf =>
    cases h with
    | succ h => simp [Valid] at hv
    | zero =>
      rw [Valid] at hv
      rw [hv.2 _ hi (by omega), hv.2 _ (by omega) hj]
  | node k L R ihL ihR =>
    cases h with
    | zero => simp [Valid] at hv
    | succ h =>
      rw [Valid] at hv
      obtain ⟨_, _, hL, hR⟩ := hv
      by_cases hjk : j < k
      · exact ihL hL hi hjk
      by_cases hki : k ≤ i
      · exact ihR hR hki hj
      exact ((hL.bounds.2 i hi (by omega)).2.trans_le (hR.bounds.2 j (by omega) hj).1).le

theorem shape_build (r : ℕ → ℕ) (h : ℕ) (hlu : l ≤ u) (a : ℕ) :
    Shape (build r h l u a) h l u := by
  induction h generalizing l u a with
  | zero =>
    rw [build]
    split <;> rw [Shape] <;> omega
  | succ h ih =>
    rw [build]
    split
    · rw [Shape]
      assumption
    · have hb := boundary_bounds (r := r) (z := a+2^h) hlu
      exact ⟨by omega, hb.1, hb.2, ih hb.1 _, ih hb.2 _⟩

/-- Cumulative integer contributions. Cut zero has rank zero before shifting. -/
def cumulative (X : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cumulative X i + X i

theorem cumulative_mono (X : ℕ → ℕ) : Monotone (cumulative X) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cumulative]
  omega

variable {n H D : ℕ} {δ : ℝ} {X : ℕ → ℕ}

/-- The root predicate checks no absolute ranks. -/
def Permitted (D : ℕ) (δ : ℝ) (X : ℕ → ℕ) (n H : ℕ) (T : Tree) : Prop :=
  Shape T (H+1) 0 (n+1) ∧ Checks D δ X T (H+1) 0 (n+1)

/-- For each shift there is a permitted tree whose decoded ranks equal
the shifted cumulative sums at all physical cuts. -/
theorem exact_shift (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (hX : cumulative X n ≤ 2^H)
    {c : ℕ} (hc : c < 2^H) :
    ∃ T : Tree, Permitted D δ X n H T ∧
      ∀ t ≤ n, decode T (H+1) 0 t = cumulative X t + c := by
  let f := fun t => cumulative X t + c
  let T := build f (H+1) 0 (n+1) 0
  have hv : Valid f T (H+1) 0 (n+1) 0 := by
    refine build_valid (Nat.zero_le _) ?_ ?_
    · exact fun i j _ hij _ => Nat.add_le_add_right (cumulative_mono X hij) c
    · intro t _ ht
      have := cumulative_mono X (show t ≤ n by omega)
      unfold f
      rw [pow_succ]
      omega
  refine ⟨T, ⟨shape_build _ _ (Nat.zero_le _) _, checks_of_exact hD hδ hv ?_⟩,
    fun t ht => hv.decode_eq (Nat.zero_le _) (by omega)⟩
  intro i _ _
  unfold f
  rw [cumulative]
  omega

/-- Score error from checking gaps and using the full meeting evaluation,
before positions are rounded to cells. This bound applies to each permitted
tree, including trees unrelated to an exact shift. -/
theorem Permitted.full_error (hp : Permitted D δ X n H T)
    (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkn : k ≤ n)
    {s : ℝ} (hs : 0 < s) {h : ℕ} (hh : h ≤ H+1) (hlo : s ≤ 2^h) (hhi : 2^h ≤ 2*s)
    (F : Score) (m : ℕ) :
    let b := decode T (H+1) 0
    |F.eval (answer s (cumulative X i) (cumulative X j))
       (answer s (cumulative X j) (cumulative X k)) -
       Full.value F m H h s (b i) (b j) (b k)| ≤
        δ + Shift.penalty H h (Full.cap m) (b j) (2^m) := by
  let b := decode T (H+1) 0
  have hv := hp.1.valid 0
  have hb : b k < 2^(H+1) := by
    simpa [b] using (hv.bounds.2 k (Nat.zero_le _) (by omega)).2
  have first := Checks.score_dist hD hδ hv hp.2 (R := fun t => (cumulative X t : ℝ))
    (fun t _ _ => by simp [cumulative])
    (Nat.zero_le _) hij hjk (by omega) hs F
  have second := Full.value_dist F m hh hb
    (hv.mono (Nat.zero_le _) hij (by omega)) (hv.mono (Nat.zero_le _) hjk (by omega)) hs hlo hhi
  exact (abs_sub_le _ _ _).trans (add_le_add first second)

end IntervalSums.Marks.Tree
