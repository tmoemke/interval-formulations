/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSkeleton
public import IntervalSums.GridWatch
public import IntervalSums.UniformFamilySize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The same physical rows for all endpoint codes

The internal comparison table may be formed with the two boundary
indices set to zero. At a fixed seed, the occupancy mask determines
the routes and the skeleton determines the internal source data.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
open ShortHeader GridFit PatternRoles Uniform
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m P e : ℕ} {Ω : Type} (d : Placement n m e Ω) (r : EndpointMode)

def changeMode : Placement n m e Ω := {d with mode := r}

variable (W W' : FullKey n m P e) (s : PhysicalSeeds m P)

private theorem choose_congr {X : Type} {p q : X → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x)
    (h : ∀ x, p x ↔ q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

theorem data_eq (h : skeleton W = skeleton W') (b : Fin e) (i : Source m) :
    ((d.changeMode r).data (W,s) b i) = d.data (W',s) b i := by
  unfold data
  apply choose_congr
  intro A
  change (A.seed = s i.1 ∧ (∀ ω, (d.changeMode r).ready (W,s) b i ω →
    A.point ω = d.sample (W',s) b i ω) ∧
    ∀ ω ξ, ¬(d.changeMode r).ready (W,s) b i ω →
      ¬(d.changeMode r).ready (W,s) b i ξ → A.point ω = A.point ξ) ↔ _
  have he (ω : Ω) : (d.changeMode r).ready (W,s) b i ω = d.ready (W',s) b i ω := by
    unfold ready
    simp only [changeMode,sample]
    rw [read_physical W W' h]
  simp only [he]

theorem supply_eq (h : skeleton W = skeleton W')
    (u u' : Routing m e) (hu : u = u') :
    (d.changeMode r).supply (W,s) u = d.supply (W',s) u' := by
  subst u'
  have he := funext fun b => funext (d.data_eq r W W' s h b)
  unfold supply
  rw [he]

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Placement

