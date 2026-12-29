/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockRoutes
public import IntervalSums.ArmReferences
public import IntervalSums.ArmSlots
public import IntervalSums.DownSlots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous verification routes through a rank node

The full descriptions use upward rows and the descending verification
paths use partial rows. They share four layers and are disjoint from
all target grids. The same embedding works when both arms meet here.
-/
namespace IntervalSums.RankData
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096

variable {n H m u x e L : ℕ} {B : Type} {X : RankData n H}

abbrev Paths (X : RankData n H) (m u x : ℕ) := X.Arm m u x ⊕ X.Down m u x

def firstThree (c : Fin 4 ↪ Fin e) : Fin 3 ↪ Fin e :=
  (⟨Fin.castLE (by decide : 3 ≤ 4),Fin.castLE_injective (by decide : 3 ≤ 4)⟩ :
    Fin 3 ↪ Fin 4).trans c

def pathsAt (X : RankData n H) (m u x : ℕ) (c : Fin 4 ↪ Fin e) :
    X.Paths m u x ↪ Fin e × Route m where
  toFun := Sum.elim (X.armPositions m u x c) (X.downPositions m u x (firstThree c))
  inj' := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl ((X.armPositions m u x c).injective he)
    · have h : none = some b.level := congrArg (fun z : Fin e × Route m => Route.level z.2) he
      contradiction
    · have h : some a.level = none := congrArg (fun z : Fin e × Route m => Route.level z.2) he
      contradiction
    · exact congrArg Sum.inr ((X.downPositions m u x (firstThree c)).injective he)

namespace Paths
variable (c : Fin 4 ↪ Fin e)

def slot (z : X.Paths m u x) := X.pathsAt m u x c z

theorem fits (z : X.Paths m u x) :
    Placement.fits (slot c z).2.1 (Route.level (slot c z).2) := by
  cases z with
  | inl a => exact True.intro
  | inr v => exact v.fit

def routing (X : RankData n H) (m u x : ℕ) (c : Fin 4 ↪ Fin e)
    (cells : Fin 16 ↪ Fin e) (turn : B → Fin (2^L)) (b : B) : Placement.Routing m e where
  cells := cells
  Y := X.Paths m u x
  slot := X.pathsAt m u x c
  scope z := Placement.scopeAt turn u b _ _ (fits c z)
  level z := Placement.at_level turn u b _ _ (fits c z)

theorem arm_scope (cells : Fin 16 ↪ Fin e) (turn : B → Fin (2^L)) (b : B)
    (a : X.Arm m u x) :
    (routing X m u x c cells turn b).scope (.inl a) = a.scope := rfl

theorem down_scope (cells : Fin 16 ↪ Fin e) (turn : B → Fin (2^L)) (b : B)
    (v : X.Down m u x) :
    (routing X m u x c cells turn b).scope (.inr v) = v.scope turn b := rfl

variable {Ω : Type} {P : ℕ} (d : Placement n m e Ω)
    (W : ShortHeader.Family n m P (ExpandedPositions.width e m))

/-- A rank-specific path can use a fixed, header-indexed route as soon
as its physical block has been assigned at this node. -/
theorem enabled (ω : Ω) (hw : W = d.choose P ω) (z : X.Paths m u x) :
    Placement.enabled W (slot c z) ↔
      (d.block ω (slot c z).1 (Route.source (slot c z).2)).isSome := by
  rw [Placement.enabled_iff W d ω hw,and_iff_right (fits c z)]

end Paths
end
end IntervalSums.RankData
