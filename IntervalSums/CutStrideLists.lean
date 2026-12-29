/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Lists for simultaneous strides of one prefix count

A cut j of the original path is cut g j in an expanded sequence of unit
slots. Only g and the interval data enter the list construction. The
sequence of prefix sums and even the strides can be chosen afterwards.
Restricting each witness to the original cuts preserves both endpoint
tests and can only decrease the number of failed updates.
-/

namespace IntervalSums.CutStrideLists
open CutCounters CutLists CutReflect CutEntry Finset

variable {I : Type} [Fintype I] {h K n B : ℕ}

def strideErrors (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (s r : ℕ → ℕ) (z : ℕ → Pair I) (i : I) :=
  rowFailures (cap (lev i)) (fun j => r j / s (lev i)) (fun j => (z j).1 i)
    (fun j => (z j).2 i) (a i) (b i)

/-- The lists are shared by every prefix satisfying the slot bounds.
The chosen entries work simultaneously for all queries. -/
def StrideGuarantee (n B : ℕ) (ω : I → ℝ) (ρ : ℝ)
    (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (g s : ℕ → ℕ) (L : ℕ → List (Pair I)) : Prop :=
  (∀ j, (L j).length = 2 ^ B) ∧
  (∀ j, ∀ z ∈ L j, ∀ i, z.1 i ≤ cap (lev i) ∧ z.2 i ≤ cap (lev i)) ∧
  ∀ r : ℕ → ℕ, Nondecreasing r → r 0 = 0 →
    (∀ j < n, r (j+1) - r j ≤ g (j+1) - g j) →
    ∃ z : ℕ → Pair I, (∀ j, z j ∈ L j) ∧
      ∑ i, ω i * (strideErrors lev cap a b s r z i : ℝ) ≤ ρ * ∑ i, ω i

/-- This transfer allows repeated cuts of g. In that case the prefix
cannot increase in a group with no slots. -/
theorem restrict_lists {ω : I → ℝ} {ρ : ℝ} {lev : I → ℕ} {cap : ℕ → ℕ}
    {a b : I → ℕ} {g s : ℕ → ℕ} {L : ℕ → List (Pair I)}
    (hω : ∀ i, 0 ≤ ω i) (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (hg : Nondecreasing g) (hg0 : g 0 = 0) (hs : ∀ t < h, s t ∣ s (t+1))
    (hL : ListGuarantee (g n) h B ω ρ lev cap (g ∘ a) (g ∘ b) L) :
    StrideGuarantee n B ω ρ lev cap a b g s (L ∘ g) := by
  obtain ⟨hl,hc,hw⟩ := hL
  refine ⟨fun j => hl (g j),fun j => hc (g j),?_⟩
  intro r hr hr0 hsize
  let E : Events h :=
    ⟨fun t => strideEvents g r n (s t), fun t ht => strideEvents_subset g r n (hs t ht)⟩
  obtain ⟨z,hz,herr⟩ := hw E (fun t _ => strideEvents_bounds g r n (s t))
  refine ⟨z ∘ g,fun j => hz (g j),le_trans ?_ herr⟩
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (hω i)
  exact strideFailures (A := fun j => (z j).1 i) (B := fun j => (z j).2 i)
    (K := cap (lev i)) hg hg0 hr hr0 hsize (s (lev i)) (hab i) (hbn i)
    (fun j _ _ => hc (g j) _ (hz (g j)) i)

/-- For fixed slots, a single family of lists supports every divisibility
chain of strides. The bound depends on the number of levels and the cap,
independently of the number of slots. -/
theorem all_strides [Nonempty I] (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hρ : 0 < ρ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hc : ∀ t ≤ h, 0 < cap t) (hK : ∀ t ≤ h, cap t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g : ℕ → ℕ) (hg : Nondecreasing g) (hg0 : g 0 = 0) :
    ∃ L, ∀ s : ℕ → ℕ, (∀ t < h, s t ∣ s (t+1)) →
      StrideGuarantee n (2*K * CutCode.rankBits ⌈24 * (K : ℝ) / ρ⌉₊ (Fintype.card I) h)
        ω ρ lev cap a b g s L := by
  obtain ⟨L,hL⟩ := counter_lists (n := g n) ω hω hρ lev cap (g ∘ a) (g ∘ b) hl hc hK
    (fun i => hg (hab i)) (fun i => hg (hbn i))
  exact ⟨L ∘ g,fun _ hs => restrict_lists hω hab hbn hg hg0 hs hL⟩

theorem stride_lists [Nonempty I] (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hρ : 0 < ρ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hc : ∀ t ≤ h, 0 < cap t) (hK : ∀ t ≤ h, cap t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g s : ℕ → ℕ) (hg : StrictMono g) (hg0 : g 0 = 0) (hs : ∀ t < h, s t ∣ s (t+1)) :
    ∃ L, StrideGuarantee n (2*K * CutCode.rankBits ⌈24 * (K : ℝ) / ρ⌉₊ (Fintype.card I) h)
      ω ρ lev cap a b g s L := by
  obtain ⟨L,hL⟩ := all_strides ω hω hρ lev cap a b hl hc hK hab hbn g
    (fun _ _ hle => hg.monotone hle) hg0
  exact ⟨L,hL s hs⟩

/-- The levels used for one coordinate in Theorem 11. Both strides and
caps agree with CutVector.dyadic_coordinate_error. -/
theorem dyadic_lists [Nonempty I] (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hρ : 0 < ρ) (lev : I → ℕ) (l : ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g : ℕ → ℕ) (hg : StrictMono g) (hg0 : g 0 = 0) :
    ∃ L, StrideGuarantee n
      (2*2^l * CutCode.rankBits ⌈24 * ((2^l : ℕ) : ℝ) / ρ⌉₊ (Fintype.card I) h)
      ω ρ lev (fun t => 2^min t l) a b g (fun t => 2^(t-l)) L :=
  stride_lists ω hω hρ lev _ a b hl (fun _ _ => Nat.pow_pos (by decide))
    (fun t _ => (CutVector.dyadic_caps t l).2) hab hbn g _ hg hg0
    (fun _ _ => Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right (Nat.le_succ _) l))

end IntervalSums.CutStrideLists
