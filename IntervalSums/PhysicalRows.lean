/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalDescriptor
public import IntervalSums.SourceRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Integral rows of a physical subdivision

Every descriptor is the restriction of the same complete assignment.
The grid index of each mark supplies the truthful replies at that
pivot. Its one-mark mass at the blank record is independent of the seed.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison.Pivot Comparison.Pivot.Band Flow.Transcript
noncomputable section

variable {z : ℕ → ℝ} {a D d f U : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) (s b : ℕ)
    (t : Comparison.Seed U hU)

def honest : Honest Unit (perfect a) s ((header a D d f c).Data a (x := perfect a)) :=
  Honest.point ((profile a D d f c).forget (admitPaths a D d f c))
    (fun K _ => (profile a D d f c).forget (admitPaths a D d f c)
      (subset_univ K) (W.full hz))
    (fun sub _ => (profile a D d f c).forget_comp (admitPaths a D d f c) sub
      (subset_univ _) (W.full hz))

def rows := (W.honest hz s).truthfulRows b t (fun _ => W.value hz)

theorem usesForget :
    (profile a D d f c).UsesForget (admitPaths a D d f c) (W.rows hz s b t) := by
  intro K J sub hj
  rfl

theorem rows_total {K : Finset (Fin (perfect a).size)} (hk : K.card ≤ s) :
    (∑ u, (W.rows hz s b t).W.mass ((W.rows hz s b t).entry K u (blank _ _ _))) = 1 := by
  refine ((W.honest hz s).rows_total
    (Honest.responses (perfect a) s b t (fun _ => W.value hz)) hk).trans ?_
  rw [Fintype.sum_unique]
  rfl

def sourceRaw : SourceRaw (Unit → Prop) (perfect a) s b d t
    ((profile a D d f c).name (admitPaths a D d f c) univ (W.full hz)) := by
  refine (W.honest hz s).sourceRaw b t (fun _ => W.value hz) (W.full hz) _ ?_
  intro _ _ i j hij he
  rw [W.name_full hz,W.name_full hz] at he
  exact W.value_order hz hij he

def rawMass (i : Fin (perfect a).size) (y : Comparison.Number d) : ℝ :=
  if y = W.value hz i then 1 else 0

theorem rawMass_total (i : Fin (perfect a).size) : ∑ y, W.rawMass hz i y = 1 := by
  simp [rawMass]

theorem single_mass (hk : (univ : Finset (Fin (perfect a).size)).card ≤ s)
    (i : Fin (perfect a).size) (y : Comparison.Number d) :
    (W.sourceRaw hz s b t).W.mass ((W.sourceRaw hz s b t).single i y (blank _ _ _)) =
      W.rawMass hz i y := by
  let H := W.honest hz s
  have he : H.holds univ (W.full hz) () := ⟨hk,rfl⟩
  change H.table.mass (Honest.accepts (Honest.responses (perfect a) s b t (fun _ => W.value hz))
    (fun ω => H.holds univ (W.full hz) ω ∧ W.value hz i = y) (blank _ _ _)) = _
  rw [Honest.accepts_blank]
  simp only [Honest.table,Fintype.sum_unique]
  have hm : H.mass () = 1 := rfl
  simp only [show (default : Unit) = () from rfl,he,true_and,hm,rawMass,eq_comm]

theorem single_total (hk : (univ : Finset (Fin (perfect a).size)).card ≤ s)
    (i : Fin (perfect a).size) :
    (∑ y, (W.sourceRaw hz s b t).W.mass ((W.sourceRaw hz s b t).single i y (blank _ _ _))) = 1 := by
  simp_rw [W.single_mass hz s b t hk]
  exact W.rawMass_total hz i

end
end IntervalSums.Anchor.Subdivision.Witness
