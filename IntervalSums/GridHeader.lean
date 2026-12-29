/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Records

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the meeting grid from a descendant

The header records the dyadic exponent and one bit relative to the
descendant's first cut. The recovered cell reader agrees with the
meeting's reader at every position, regardless of which thresholds are
still pending. A height with zero total weight uses the same encoding.
-/
namespace IntervalSums.Packets
open Geometry Marks Prices
noncomputable section

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ) (m : ℕ)

/-- Interpret a header using just the current height and the left cut.
A missing header is read as zero. -/
def gridRead (e l k δ : ℕ) (g : Header n) : ℕ → ℕ :=
  let T := Grid.coord n (weight P L w (e+δ-k)) (Rounding.cuts P)
  match g with
  | none => fun _ => 0
  | some (s,b) => fun v =>
    Grid.cell (Route.recover s.val (T l) b) ((2:ℝ)^s.val / resolution m k) (T v)

theorem exponent_lt_digits (hn : 0 < n) (cuts : Fin 3 → D → ℕ)
    (l r : ℕ) (hr : r ≤ n) :
    let T := Grid.coord n w cuts
    Grid.exponent (T (r+1) - T l) < digits n := by
  intro T
  have he : T (n+1) ≤ 5 * n := by
    rcases (Grid.total_nonneg w).eq_or_lt with hz | hp
    · have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
      simp only [T, Grid.coord, ← hz, div_zero, zero_mul, add_zero, Nat.cast_succ]
      linarith
    · exact Grid.coord_end_le _ _ _ hn hp
  have hs : T (r+1) - T l ≤ 5*n := (sub_le_self _ (Grid.coord_nonneg ..)).trans
    (((Grid.coord_strictMono ..).monotone (Nat.succ_le_succ hr)).trans he)
  unfold digits Grid.exponent
  apply Nat.lt_succ_of_le
  apply Nat.find_min'
  apply hs.trans
  exact_mod_cast (Nat.le_succ (5*n)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem pack_grid (hn : 0 < n) (e k δ : ℕ) {l r v : ℕ}
    (hl : l ≤ v) (hv : v ≤ r+1) (hr : r ≤ n) :
    ∃ g : Header n, gridRead P L w m e v k δ g =
      readCell P (weight P L w (e+δ-k)) (resolution m k) l r := by
  let W := weight P L w (e+δ-k)
  let T := Grid.coord n W (Rounding.cuts P)
  let s := Grid.exponent (T (r+1) - T l)
  have hs : s < digits n := exponent_lt_digits W hn _ l r hr
  have ht : Monotone T := (Grid.coord_strictMono ..).monotone
  obtain ⟨b,hb⟩ := Route.header (T l) (T (r+1)) (T v) (Grid.coord_nonneg ..) (ht hl) (ht hv)
  refine ⟨some (⟨s,hs⟩,b), ?_⟩
  funext t
  change Grid.cell (Route.recover s (T v) b) ((2:ℝ)^s / resolution m k) (T t) = _
  rw [hb]
  rfl

/-- All headers at any occupied node can be supplied simultaneously.
The two indices respectively denote the correction distance and the
number of turns back to the meeting. -/
theorem pack_headers (hn : 0 < n) {e a : ℕ} (ha : a ∈ X.occupied e) :
    ∃ gs : Headers n m, ∀ k : Fin (Full.cap m), ∀ δ : Fin (2*Full.cap m),
      let M := X.block (e+δ.val) (a / 2^δ.val)
      gridRead P L w m e (X.block e a).lo k.val δ.val (gs k δ) =
        readCell P (weight P L w (e+δ.val-k.val)) (resolution m k.val) M.lo M.hi := by
  have h (k : Fin (Full.cap m)) (δ : Fin (2*Full.cap m)) :
      let M := X.block (e+δ.val) (a / 2^δ.val)
      ∃ g : Header n, gridRead P L w m e (X.block e a).lo k.val δ.val g =
        readCell P (weight P L w (e+δ.val-k.val)) (resolution m k.val) M.lo M.hi := by
    obtain ⟨hl,hu⟩ := X.block_nested (k := δ.val) ha rfl
    exact pack_grid P L w m hn e k δ hl
      (Nat.le_succ_of_le ((X.block e a).nonempty.trans hu)) (X.block_hi ..)
  choose gs hgs using h
  exact ⟨gs,hgs⟩

end
end IntervalSums.Packets
