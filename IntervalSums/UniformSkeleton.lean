/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformKey
public import IntervalSums.BlockRoutes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Endpoint codes leave the route and physical subdivision fixed

The stored mask determines the set of occupied slots. Relative
displacements and length exponents determine the physical headers.
Only the two endpoint cells may depend on the comparison answers.
-/
namespace IntervalSums.Upper.Uniform
open Classical ShortHeader NamedKey NamedKey.GridFit NamedKey.ExpandedPositions
  NamedKey.PatternRoles
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m P e L : ℕ} (W W' : FullKey n m P e)

theorem skeleton_encode (d d' : EndpointMode)
    (level : Fin e → Source m → ℕ) (ref : Fin e → Source m → ℝ) :
    skeleton (d.encode level ref W) = skeleton (d'.encode level ref W) := by
  funext i
  simp only [skeleton,EndpointMode.encode]
  split
  · rfl
  cases W i.1 i.2 <;> cases d <;> cases d' <;> rfl

theorem same_entry (h : skeleton W = skeleton W') (j : Fin (ExpandedPositions.width e m))
    (k : Fin (Full.cap m)) :
    (W j k).map stub = (W' j k).map stub := congrFun h (j,k)

theorem read_physical (h : skeleton W = skeleton W') (v : Fin e → Source m → ℝ)
    (b : Fin e) (i : Source m) :
    (ExpandedPositions.read v W b i).map (fun V => V.physical P) =
    (ExpandedPositions.read v W' b i).map (fun V => V.physical P) := by
  let f (z : Stub n m) := (ShortHeader.decode (fill P z) (v b i)).physical P
  have he := congrArg (Option.map f) (same_entry W W' h (position b i) i.1)
  simp only [Option.map_map] at he
  simp only [ExpandedPositions.read,Option.map_map]
  exact he

def mask (W : FullKey n m P e) (j : Fin e × Route m) :=
  (W (position j.1 (Route.source j.2)) (Route.source j.2).1).isSome

theorem mask_eq (h : skeleton W = skeleton W') : mask W = mask W' := by
  funext j
  have he := congrArg Option.isSome (same_entry W W' h
    (position j.1 (Route.source j.2)) (Route.source j.2).1)
  simpa only [Option.isSome_map] using! he

variable {B : Type} (turn : B → Fin (2^L)) (u : ℕ) (b : B) (c : Fin 16 ↪ Fin e)

def masked (f : Fin e × Route m → Bool) : Placement.Routing m e where
  cells := c
  Y := {j : Fin e × Route m // Placement.fits j.2.1 (Route.level j.2) ∧ f j}
  slot := ⟨Subtype.val,Subtype.val_injective⟩
  scope j := Placement.scopeAt turn u b j.val.2.1 (Route.level j.val.2) j.property.1
  level j := Placement.at_level turn u b j.val.2.1 (Route.level j.val.2) j.property.1

theorem routes_eq (h : skeleton W = skeleton W') :
    Placement.routes turn u b W c = Placement.routes turn u b W' c :=
  congrArg (masked turn u b c) (mask_eq W W' h)

end
end IntervalSums.Upper.Uniform

