/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockOrigin
public import IntervalSums.SourceReserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Installing physical blocks in the reserved catalogue

The packed short headers supply all physical sources, including the
verification positions. The route and the set of occupied blocks need
not depend on any comparison policy. At a present entry the grid and
the transcript both read the canonical subdivision of the assigned block.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
open Classical Flow GridFit PatternRoles
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m P e : ℕ} {Ω V : Type}

set_option genInjectivity false in
/-- Positions of verification occurrences and the reserved grid colors. -/
structure Routing (m e : ℕ) where
  cells : Fin 16 ↪ Fin e
  Y : Type
  slot : Y ↪ Fin e × Route m
  scope : ∀ j, Origin.Scope (slot j).2.1
  level : ∀ j, (scope j).level = Route.level (slot j).2

def fallback (seed : PhysicalSeeds m P) : PhysicalHeaders m where
  up k _ := (dummy k seed).H
  verify k _ := (dummy k seed).H
  grid k _ _ := (dummy k seed).H

def supply (d : Placement n m e Ω) (w : Context n m P (width e m)) (u : Routing m e) :
    Supply m P e Ω where
  data := d.data w
  fallback := fallback w.2
  cells := u.cells
  Y := u.Y
  slot := u.slot
  scope := u.scope
  level := u.level

variable (d : V → Placement n m e Ω) (u : V → Context n m P (width e m) → Routing m e)

def supplies (v : V) (w : Context n m P (width e m)) := (d v).supply w (u v w)

variable (raw : V → Context n m P (width e m) → Fin e → Raw n m P (width e m) Ω)
    (k : V → Distance m) (h : V → ℕ)
    (verify : ∀ v w, (u v w).Y → Policy)
    (search : ∀ v (_ : Context n m P (width e m)), Reserved (k v) (h v) → Bool → Policy)

def install : Installation n m P (width e m) e Ω V :=
  Supply.install (supplies d u) (fun ω v => (d v).choose P ω) raw k h verify search

variable [DecidableEq V] (x : Ω → Flow.Tree V)

theorem same_layout (verify' : ∀ v w, (u v w).Y → Policy)
    (search' : ∀ v (_ : Context n m P (width e m)), Reserved (k v) (h v) → Bool → Policy) :
    (install d u raw k h verify search).catalogue.layout x =
      (install d u raw k h verify' search').catalogue.layout x :=
  Supply.same_layout (supplies d u) (fun ω v => (d v).choose P ω)
    raw k h verify search x rfl verify' search'

variable (v : V) (w : Context n m P (width e m))
    (z : ((supplies d u v w).watch (verify v w)).Transcript) (ω : Ω)

/-- All three conditions of a present context, including the exact
transcript, follow from its nonzero mass. -/
theorem present_iff :
    ((install d u raw k h verify search).catalogue.view x v w z).mass ω ≠ 0 ↔
      (0 < (x ω).count v ∧ w.1 = (d v).choose P ω) ∧
        z = ((supplies d u v w).watch (verify v w)).actual ω := by
  letI : NeZero e := ⟨Nat.ne_zero_of_lt ((u v w).cells 0).isLt⟩
  have he : ((install d u raw k h verify search).catalogue.view x v w z).mass ω =
      if (0 < (x ω).count v ∧ w.1 = (d v).choose P ω) ∧
        z = ((supplies d u v w).watch (verify v w)).actual ω then 1 else 0 :=
    Supply.mass (supplies d u) (fun ω v => (d v).choose P ω) raw k h verify search x v w z ω
  rw [he]
  split <;> simp [*]

variable (hz : ((install d u raw k h verify search).catalogue.view x v w z).mass ω ≠ 0)

include hz in
/-- At either argument of a reserved role the actual grid values are those
of the block, with the supplied search policy and the context seed. -/
theorem grid_value (j : Reserved (k v) (h v)) (a : Bool) :
    let loc := coordinate (u v w).cells (k v) (h v) j.val a
    ∀ B : Touching n loc.2.1 ((d v).ref loc.1 loc.2), (d v).block ω loc.1 loc.2 = some B →
      (((install d u raw k h verify search).catalogue.view x v w z).D loc.1 loc.2).value ω =
        (B.origin ((d v).coord loc.1 loc.2) ((d v).sep loc.1 loc.2) ((d v).zero loc.1 loc.2) w.2).vector (search v w j a) () := by
  intro loc B hB
  have hw := ((present_iff d u raw k h verify search x v w z ω).mp hz).1.2
  refine ((supplies d u v w).site_value (k v) (h v) (verify v w) (search v w) z j a ω).trans ?_
  exact Origin.vector_eq ((d v).present w loc.1 loc.2 ω hw B hB) (search v w j a)

include hz in
/-- The scan types depend on their headers. Equality of the physical
points identifies the actual transcript with the canonical block scan. -/
theorem transcript (j : (u v w).Y) :
    let b := ((u v w).slot j).1
    let i := Route.source ((u v w).slot j).2
    ∀ B : Touching n i.1 ((d v).ref b i), (d v).block ω b i = some B →
      HEq (z j) ((B.origin ((d v).coord b i) ((d v).sep b i) ((d v).zero b i) w.2).scan
        (verify v w j) ((u v w).scope j) ()) := by
  intro b i B hB
  obtain ⟨⟨_,hw⟩,he⟩ := (present_iff d u raw k h verify search x v w z ω).mp hz
  rw [he]
  exact Origin.scan_eq ((d v).present w b i ω hw B hB) (verify v w j) ((u v w).scope j)

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
