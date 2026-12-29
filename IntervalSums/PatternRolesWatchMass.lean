/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification vector as the local context

Use all simultaneous verification tests, including earlier choices
on the same physical origin. Their joint mass is concentrated on a
single context. The same identity holds after installing every grid.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e P h n r : ℕ} {R V Ω : Type}

set_option genInjectivity false in
structure Watch (m e P : ℕ) (Ω V : Type) where
  slot : V ↪ Fin e × Route m
  data : ∀ j, Origin P Ω (slot j).2.1
  policy : V → Policy
  scope : ∀ j, Origin.Scope (slot j).2.1
  level : ∀ j, (scope j).level = Route.level (slot j).2

namespace Watch

variable (d : Watch m e P Ω V)

abbrev Transcript := ∀ j, (d.data j).Trace (d.scope j)

def finite : Fintype d.Transcript := by
  letI : Fintype V := Fintype.ofInjective d.slot d.slot.injective
  unfold Transcript
  infer_instance

attribute [local instance] finite

def actual (ω : Ω) : d.Transcript := fun j => (d.data j).scan (d.policy j) (d.scope j) ω

def location : V ↪ Fin e × Source m :=
  ⟨fun j => ((d.slot j).1,Route.source (d.slot j).2),fun _ _ he => by
    have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    exact d.slot.injective (Prod.ext hl (Route.injective hr))⟩

theorem separate {roles : R ↪ Role m} {k : Distance m} {c : Fin 16 ↪ Fin e}
    (j : V) (u : R × Bool) : d.location j ≠ paired roles c k h u :=
  fun he => Route.disjoint (d.slot j).2 (roles u.1) (distance k h (roles u.1) u.2)
    (congrArg Prod.snd he)

def single (j : V) : Layer m P Ω d.Transcript :=
  Layer.single (Route.cell (d.slot j).2 (d.data j) (d.policy j) (d.scope j) (d.level j)
    (fun z : d.Transcript => z j))

def checks : Checks m e P Ω V d.Transcript where
  ix := d.location
  test := d.single
  ok j ω z := d.actual ω j = z j
  weight j z ω := by
    let B := Route.cell (d.slot j).2 (d.data j) (d.policy j) (d.scope j) (d.level j)
      (fun z : d.Transcript => z j)
    have hw := (congrArg (fun cell => (cell.read z).weight ω) (Layer.single_at B)).trans
      (Route.weight (d.slot j).2 (d.data j) (d.policy j) (d.scope j) (d.level j)
        (fun z : d.Transcript => z j) z ω)
    refine hw.trans ?_
    by_cases h : d.actual ω j = z j
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm

variable (H : PhysicalHeaders m)
    {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)
    (c : Fin 16 ↪ Fin e) (gate : Ω → Prop) (header : Fin e → Context n m P r)

def background := d.checks.background H

def packed := a.packed c (d.background H)

def view (z : d.Transcript) := Layer.view gate (d.packed H a c) header z

theorem product (z : d.Transcript) (ω : Ω) :
    ∏ b, (d.background H b).weight z ω = if z = d.actual ω then 1 else 0 := by
  rw [background,d.checks.product]
  exact if_congr ⟨fun he => (funext he).symm,fun he => congrFun he.symm⟩ rfl rfl

theorem mass [NeZero e] (z : d.Transcript) (ω : Ω) :
    (d.view H a c gate header z).mass ω =
      if gate ω ∧ z = d.actual ω then 1 else 0 := by
  rw [view,packed,background,d.checks.mass H a c gate header (fun j u => d.separate j u)]
  apply if_congr _ rfl rfl
  exact and_congr_right (fun _ => ⟨fun he => (funext he).symm,fun he => congrFun he.symm⟩)

theorem indicator [NeZero e] (z : d.Transcript) (ω : Ω) :
    (d.view H a c gate header z).mass ω =
      (if gate ω then (1:ℝ) else 0) * (if z = d.actual ω then 1 else 0) := by
  rw [d.mass]
  by_cases hg : gate ω <;> simp [hg]

theorem test [NeZero e] (ω : Ω) (f : d.Transcript → ℝ) :
    ∑ z, (d.view H a c gate header z).mass ω * f z =
      if gate ω then f (d.actual ω) else 0 := by
  simp_rw [d.indicator H a c gate header]
  by_cases hg : gate ω <;> simp [hg,ite_mul]

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles
