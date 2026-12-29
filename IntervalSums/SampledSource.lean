/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RetainedMass
public import IntervalSums.ScaleSource
public import IntervalSums.PhysicalAnswer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Seed-dependent distributions of actual subdivisions

At a fixed header, the sampled trees may have different shapes and
different coordinates. Their weights may depend on the comparison seed.
For a given retained mark we ask for its joint mass with its cell name
and local number, summed over trees. These equations suffice to bound
the discrepancy of the actual answers of the search.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Flow.Transcript
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Cell}
    {J I : Type} [Fintype J] [Fintype I] {z : J → ℕ → ℝ} {g : J → ℝ}
    (W : ∀ j, Witness (z j) D a d f (perfect a).size (g j) c)
    (hz : ∀ j, Monotone (z j)) (α r : I → ℝ)
    (σ : J → Seed U hU → ℝ) (hp : ∀ j t, 0 ≤ σ j t)

def sampledMass (l : LeafName (perfect a).size D f) (i : Fin (perfect a).size)
    (t : Seed U hU) (y : Number d) :=
  ∑ j with (W j).leaf (hz j) i = l ∧ (W j).value (hz j) i = y, σ j t

def sampled (j : J) : Full.Tables ((W j).full (hz j)) (Unit → Prop) U hU :=
  fun t => ((W j).fullTables (hz j) hU t).scale (hp j t)

omit [Fintype J] in
theorem sample_total (j : J) (t : Seed U hU) (i : Fin (perfect a).size) :
    (∑ y, (sampled W hz σ hp j t).W.mass
      ((sampled W hz σ hp j t).single i y (blank _ _ _))) = σ j t := by
  simp only [sampled, SourceRaw.scale_single, ← mul_sum, fullTables]
  rw [(W j).single_total (hz j) (2^a) 0 t (full_cap a),mul_one]

theorem sampled_at (l : LeafName (perfect a).size D f) (i : Fin (perfect a).size)
    (t : Seed U hU) (y : Number d) :
    (profile a D d f c).retainedMass (admitPaths a D d f c) (fun j => (W j).full (hz j))
      (sampled W hz σ hp) l i t y = sampledMass W hz σ l i t y := by
  rw [Cells.retainedMass, sampledMass, sum_filter, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [(W j).name_full]
  simp only [sampled, SourceRaw.scale_single, fullTables,
    (W j).single_mass (hz j) (2^a) 0 t (full_cap a),rawMass]
  by_cases e : (W j).leaf (hz j) i = l <;> by_cases q : (W j).value (hz j) i = y <;>
    simp [e,q,eq_comm (a := y)]

def answer (j : J) (t : Seed U hU) :=
  (W j).decoded (hz j) α r t ((W j).reply (hz j) α r t)

omit [Fintype J] in
theorem sample_loss (j : J) (t : Seed U hU) :
    (∑ v, ∑ i, Full.loss ((W j).full (hz j)) α r (sampled W hz σ hp j) t v i) =
      σ j t * ∑ i, mismatch α r ((W j).positions i) (answer W hz α r j t i) := by
  have eq (v i) : Full.loss ((W j).full (hz j)) α r (sampled W hz σ hp j) t v i =
      σ j t * Full.loss ((W j).full (hz j)) α r ((W j).fullTables (hz j) hU) t v i :=
    (profile a D d f c).scale_loss (admitPaths a D d f c) ((W j).full (hz j))
      α r (full_scale a) (full_cap a) ((W j).fullTables (hz j) hU) (hp j) t v i
  simp_rw [eq, (W j).loss_eq, ← mul_sum]
  rw [(W j).sum_reply]
  rfl

include hp in
theorem sampled_charge (t₀ : Seed U hU) (hd : d+10 ≤ U) (hn : D^4 ≤ U)
    (hm : ∀ l i t y, sampledMass W hz σ l i t y = sampledMass W hz σ l i t₀ y) :
    (∑ t, ∑ j, σ j t * ∑ i, mismatch α r ((W j).positions i) (answer W hz α r j t i)) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j, σ j t₀) * Grid.total α) := by
  let G := profile a D d f c
  let A := admitPaths a D d f c
  let u := fun j => (W j).full (hz j)
  have he : ∀ j, ∀ l ∈ G.used A (u j), G.first l + G.n l ≤ (perfect a).size := by
    intro j l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact in_bounds (W j) (hz j) i
  have hn' : ∀ l, G.n l ≤ U := by
    intro l
    change l.n ≤ U
    cases h : l.fine
    · rw [l.single h]; omega
    · exact (l.small h).trans hn
  simp_rw [← sample_loss W hz α r σ hp]
  apply G.retained_charge A u α r (full_scale a) (full_cap a) (sampled W hz σ hp)
    he σ (sample_total W hz σ hp) t₀ hd hn' (fun j => hp j t₀)
  intro l i t y
  exact (sampled_at W hz σ hp l i t y).trans
    ((hm l i t y).trans (sampled_at W hz σ hp l i t₀ y).symm)

end
end IntervalSums.Anchor.Subdivision.Witness
