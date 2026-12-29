/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalDescriptor
public import IntervalSums.SourceRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A source using the full dyadic pivot budget

The full table contains the q-1 interior marks at resolution q. Its
common parameter is q, so no search pays a logarithmic overhead for
sparsity. The descriptor and the individual raw marginals may be fixed
before choosing the objective.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Anchor Subdivision Subdivision.Witness Flow.Transcript
noncomputable section

theorem full_scale (a : ℕ) : Scale (perfect a) (perfect a).size a 0 (2^a) where
  height := (perfect_height a).le
  span := by rw [perfect_size]; exact Nat.sub_le _ _
  pos := Nat.two_pow_pos _
  enough := by simp

theorem full_cap (a : ℕ) :
    (univ : Finset (Fin (perfect a).size)).card ≤ 2^a := by
  simp [perfect_size]

variable {a D d f U : ℕ} {hU : 0 < U} {c : Anchor.Cell} {C I : Type} [Fintype I]

abbrev Full (a D d f : ℕ) (c : Anchor.Cell) :=
  (header a D d f c).Data a (x := perfect a) univ

namespace Full
variable (u : Full a D d f c)

def names := (profile a D d f c).name (admitPaths a D d f c) univ u

def InBounds := ∀ i, (names u i).first + (names u i).n ≤ (perfect a).size

abbrev Tables (C : Type) (U : ℕ) (hU : 0 < U) :=
  ∀ t : Seed U hU, SourceRaw C (perfect a) (2^a) 0 d t (names u)

variable (α r : I → ℝ) (L : Tables u C U hU)

def loss (t : Seed U hU) (z : Replies (perfect a).size (walks (2^a) 0) U)
    (j : Fin (perfect a).size) :=
  (profile a D d f c).loss (admitPaths a D d f c) u α r
    (full_scale a) (full_cap a) L t z j

theorem charge (he : InBounds u) (hd : d+10 ≤ U) (hn : D^4 ≤ U)
    (w : Fin (perfect a).size → Number d → ℝ)
    (hw : ∀ t i y, (L t).W.mass ((L t).single i y (blank _ _ _)) = w i y)
    {M : ℝ} (hM : 0 ≤ M) (ht : ∀ i, ∑ y, w i y = M) :
    (∑ t, ∑ z, ∑ i, loss u α r L t z i) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total α) := by
  apply (profile a D d f c).source_charge (admitPaths a D d f c) u α r
    (full_scale a) (full_cap a) L w _ hd _ hw hM ht
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact he i
  intro l _
  change l.n ≤ U
  cases h : l.fine
  · rw [l.single h]
    omega
  · exact (l.small h).trans hn

end Full

theorem in_bounds {z : ℕ → ℝ} {g : ℝ}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) :
    Full.InBounds (W.full hz) := by
  intro i
  rw [Full.names,W.name_full hz]
  exact W.leaf_end hz i

end
end IntervalSums.Comparison.Pivot.Band
