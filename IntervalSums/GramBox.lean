/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramCount
public import IntervalSums.GramLeafName

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Separate tests for one rounded mark

Guess the path of the mark and the two sets of indices inside its
terminal cell and the parent. Every surviving test factors over the
individual marks. There is a unique consistent guess, including
when several thresholds coincide.
-/
namespace IntervalSums.Anchor.Subdivision.Slice
open Classical Finset Comparison.Pivot.Band
noncomputable section

def paths (f : ℕ) : Finset (List Bool) :=
  (range (f+2)).biUnion fun j => univ.image (List.ofFn : (Fin j → Bool) → List Bool)

theorem mem_paths {f : ℕ} {p : List Bool} (h : p.length ≤ f+1) : p ∈ paths f := by
  refine mem_biUnion.mpr ⟨p.length,mem_range.mpr (by omega),?_⟩
  exact mem_image.mpr ⟨p.get,mem_univ _,List.ofFn_get _⟩

theorem paths_card (f : ℕ) : (paths f).card ≤ (f+2)*2^(f+1) := by
  refine card_biUnion_le.trans ?_
  have h : ∀ j ∈ range (f+2),
      (univ.image (List.ofFn : (Fin j → Bool) → List Bool)).card ≤ 2^(f+1) := by
    intro j hj
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum h

def validEnd (D a : ℕ) (g : ℝ) (c : Cell) (p : List Bool) (s t : Finset ℕ) :=
  p ≠ [] ∧ ¬ need D a (p.length-1) g s (follow c p) ∧
    (1 < p.length → need D a (p.dropLast.length-1) g t (follow c p.dropLast))

def gateMember (c : Cell) (p : List Bool) (s t : Finset ℕ) (j : ℕ) (v : ℝ) :=
  (j ∈ s ↔ (follow c p).Contains v) ∧ (j ∈ t ↔ (follow c p.dropLast).Contains v)

variable {a D f N : ℕ} {z : ℕ → ℝ} {g : ℝ} {c : Cell} {p : List Bool}
    {s t : Finset ℕ}

theorem gateMember_iff (hs : s ⊆ range N) (ht : t ⊆ range N) :
    (∀ j ∈ range N, gateMember c p s t j (z j)) ↔
      s = enclosed N z (follow c p) ∧ t = enclosed N z (follow c p.dropLast) := by
  constructor
  · intro h
    constructor
    · ext j
      rw [mem_enclosed,← mem_range]
      exact ⟨fun hj => ⟨hs hj,(h _ (hs hj)).1.mp hj⟩,fun ⟨hj,hc⟩ => (h _ hj).1.mpr hc⟩
    · ext j
      rw [mem_enclosed,← mem_range]
      exact ⟨fun hj => ⟨ht hj,(h _ (ht hj)).2.mp hj⟩,fun ⟨hj,hc⟩ => (h _ hj).2.mpr hc⟩
  rintro ⟨rfl,rfl⟩ j hj
  simp [gateMember,mem_enclosed,mem_range.mp hj]

def gate (D a f : ℕ) (g : ℝ) (c : Cell) (p : List Bool) (s t : Finset ℕ)
    (x : ℝ) (i j : ℕ) (v : ℝ) : ℚ :=
  if gateMember c p s t j v ∧ (j = i → validEnd D a g c p s t ∧ i ∈ s ∧
    (refineCell (follow c p) (levels D (localBits D) (f+1-p.length) s) v).lo ≤ x)
  then 1 else 0

end
end IntervalSums.Anchor.Subdivision.Slice

