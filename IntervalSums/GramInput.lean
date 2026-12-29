/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalCoordinate
public import IntervalSums.RationalData
public import IntervalSums.GramSwitch
public import IntervalSums.PacketSignedTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational tables for the joint formulation

The LP uses every incidence, including queries without a requested
score. The input therefore gives both endpoint cuts per query in
addition to the address table used by the example optimization problem.
-/
namespace IntervalSums.Signed.Gram
open Enumerate TurnRead.Physical Scale.Rational

variable {n : ℕ} {S A I Z : Type} {P : Instance n A S I Z} {μ : I → ℝ}

structure Input (P : Instance n A S I Z) (μ : I → ℝ) extends Enumerate.Data P where
  endpoints : I × Bool → ℕ
  mass : I → ℚ
  endpoints_eq : ∀ j, endpoints j =
    if j.2 then (P.query j.1).b.val else (P.query j.1).a.val
  mass_eq : ∀ i, (mass i : ℝ) = μ i

namespace Input

variable (d : Input P μ) (ε : ℚ) (q : Enumerate.Input I)

def plan := prepare n ε (q.data.map d.scale)
def level (i : I) := (d.plan ε q).level (d.scale i)
def units (i : Fin n) (a : A) := (d.plan ε q).unit (d.contribution i a)
def size (i : I) := (d.plan ε q).scale (d.scale i)

variable [Fintype I]

def coords (weighted : Bool) :=
  Raw.coordinate n (d.level ε q) d.mass d.endpoints weighted

theorem reduction [Nonempty I] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ V : Scale.Reduction n (Scale.scales P) (ε:ℝ), Matches (d.plan ε q) V :=
  for_instance P hn he he' d.scale d.scale_eq q.data q.complete

variable {V : Scale.Reduction n (Scale.scales P) (ε:ℝ)} (h : Matches (d.plan ε q) V)
include h

theorem level_eq (i : I) :
    d.level ε q i = (Scale.levels P V).height i := by
  rw [level,h.level,d.scale_eq]
  rfl

theorem units_eq : d.units ε q = Ordinary.integerTable P V := by
  funext i a
  rw [units,h.unit,d.contribution_eq]
  rfl

theorem scale_eq' (i : I) : (d.size ε q i : ℝ) = (Scale.levels P V).scale i := by
  rw [size,h.scale,d.scale_eq]
  rfl

theorem coords_eq (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (a i : ℕ) :
    (d.coords ε q weighted a i : ℝ) = (heights P V μ hμ weighted).T a i :=
  Raw.coordinate_eq (heights P V μ hμ weighted) _ _ _ weighted
    (d.level_eq ε q h) d.mass_eq d.endpoints_eq (by cases weighted <;> simp [heights]) a i

@[macro_inline] def prices : PriceData P (Scale.levels P V) (fun _ => 0) where
  level z := d.level ε q (d.index z)
  cuts := d.cuts
  weight _ := 0
  scale z := d.size ε q (d.index z)
  score := d.score
  level_eq := by
    funext z
    rw [d.index_eq,d.level_eq ε q h]
    rfl
  cuts_eq := d.cuts_eq
  weight_eq := by funext; simp
  scale_eq z := by
    rw [d.index_eq,d.scale_eq' ε q h]
  score_eq := d.score_eq

end Input
end IntervalSums.Signed.Gram

