/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceSelect
public import IntervalSums.PatternRolesReserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Installing a fixed supply of physical sources

The supply gives a subdivision and a seed at every physical position.
A site reserves all roles allowed by the distances and height. The
objective determines which roles to read and the comparison policies.
Selecting these roles keeps the installed columns and the physical
source at every selected position.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

set_option genInjectivity false in
structure Supply (m P e : ℕ) (Ω : Type) where
  data : Fin e → ∀ i : Source m, Origin P Ω i.1
  fallback : PhysicalHeaders m
  cells : Fin 16 ↪ Fin e
  Y : Type
  slot : Y ↪ Fin e × Route m
  scope : ∀ j, Origin.Scope (slot j).2.1
  level : ∀ j, (scope j).level = Route.level (slot j).2

namespace Supply

variable {m P n r e : ℕ} {Ω V : Type} (A : Supply m P e Ω)

def gridAt (k : Distance m) (h : ℕ) (u : Role m) (a : Bool) :
    Origin P Ω (distance k h u a) :=
  let loc := coordinate A.cells k h u a
  A.data loc.1 loc.2

def watch (verify : A.Y → Policy) : Watch m e P Ω A.Y where
  slot := A.slot
  data j := A.data (A.slot j).1 (Route.source (A.slot j).2)
  policy := verify
  scope := A.scope
  level := A.level

def orig (k : Distance m) (h : ℕ) (search : Reserved k h → Bool → Policy) :
    Origins P Ω (reserved k h) k h where
  active := reserved_active k h
  data j := A.gridAt k h j.val
  policy := search

def site (k : Distance m) (h : ℕ) (verify : A.Y → Policy)
    (search : Reserved k h → Bool → Policy) : Site m P e Ω where
  R := Reserved k h
  roles := reserved k h
  distance := k
  h := h
  orig := A.orig k h search
  Y := A.Y
  watch := A.watch verify
  fallback := A.fallback
  cells := A.cells

theorem watch_actual (verify : A.Y → Policy) (ω : Ω) (j : A.Y) :
    (A.watch verify).actual ω j =
      (A.data (A.slot j).1 (Route.source (A.slot j).2)).scan (verify j) (A.scope j) ω := rfl

theorem site_value (k : Distance m) (h : ℕ) (verify : A.Y → Policy)
    (search : Reserved k h → Bool → Policy) (z : (A.watch verify).Transcript)
    (j : Reserved k h) (a : Bool) (ω : Ω) :
    let loc := coordinate A.cells k h j.val a
    ((((A.site k h verify search).frame.atLayer loc.1).atCell loc.2).read z).value ω =
      (A.gridAt k h j.val a).vector (search j a) ω :=
  (A.orig k h search).value A.cells ((A.watch verify).background A.fallback) j a z ω

variable (F : V → Context n m P r → Supply m P e Ω)
    (choose : Ω → V → Headers n m P r)
    (raw : V → Context n m P r → Fin e → Raw n m P r Ω)
    (k : V → Distance m) (h : V → ℕ)
    (verify : ∀ v w, (F v w).Y → Policy)
    (search : ∀ v (_ : Context n m P r), Reserved (k v) (h v) → Bool → Policy)

def install : Installation n m P r e Ω V where
  choose := choose
  sites v w := (F v w).site (k v) (h v) (verify v w) (search v w)
  raw := raw

variable [DecidableEq V] (x : Ω → Flow.Tree V)

/-- The entire installed layout is independent of every comparison
policy. The distances may be supplied by any equal table. -/
theorem same_layout {k' : V → Distance m} (hk : k = k')
    (verify' : ∀ v w, (F v w).Y → Policy)
    (search' : ∀ v (_ : Context n m P r), Reserved (k' v) (h v) → Bool → Policy) :
    (install F choose raw k h verify search).catalogue.layout x =
      (install F choose raw k' h verify' search').catalogue.layout x := by
  subst k'
  exact (install F choose raw k h verify search).same_layout verify' search' x

theorem mass [NeZero e] (v : V) (w : Context n m P r)
    (z : ((F v w).watch (verify v w)).Transcript) (ω : Ω) :
    ((install F choose raw k h verify search).catalogue.view x v w z).mass ω =
      if (0 < (x ω).count v ∧ w.1 = choose ω v) ∧
        z = ((F v w).watch (verify v w)).actual ω then 1 else 0 :=
  by
    rw [CatalogueData.mass]
    exact if_congr Iff.rfl rfl rfl

section Scheduled
open Decorated

variable {H D : ℕ} {Y S I Z B : Type} {Q : Instance n Y S I Z}
    (state : V → State n H D S B) (d : Schedule Q H D m B)
    (policy : ∀ v (_ : Context n m P r),
      Reserved (d.distances (state v)) (state v).1.level.val → Bool → Policy)

/-- Take the state of each ordinary tuple, for example its source. -/
abbrev scheduled :=
  install F choose raw (fun v => d.distances (state v))
    (fun v => (state v).1.level.val) verify policy

theorem schedule_layout (d' : Schedule Q H D m B)
    (hd : ∀ v, d.distances (state v) = d'.distances (state v))
    (verify' : ∀ v w, (F v w).Y → Policy)
    (policy' : ∀ v (_ : Context n m P r),
      Reserved (d'.distances (state v)) (state v).1.level.val → Bool → Policy) :
    (scheduled F choose raw verify state d policy).catalogue.layout x =
      (scheduled F choose raw verify' state d' policy').catalogue.layout x :=
  same_layout F choose raw _ _ verify policy x (funext hd) verify' policy'

variable (v : V) (w : Context n m P r) (z : ((F v w).watch (verify v w)).Transcript)

theorem live_value (j : d.Local (state v)) (a : Bool) (ω : Ω) :
    let k := d.distances (state v)
    let h := (state v).1.level.val
    let loc := coordinate (F v w).cells k h j.val a
    (((scheduled F choose raw verify state d policy).catalogue.view x v w z).D
      loc.1 loc.2).value ω =
      ((F v w).gridAt k h j.val a).vector (policy v w (d.reserve (state v) j) a) ω :=
  (F v w).site_value _ _ (verify v w) (policy v w) z (d.reserve (state v) j) a ω

variable (X J C : d.Local (state v) → Type)
    (cut : ∀ j, Bool → X j → ℝ)
    (order : ∀ j, (J j ⊕ C j) ≃ Fin (slots
      (q (d.distances (state v)) (state v).1.level.val j.val) j.val.1.val j.val.2.2.val))

/-- The selected experiment is indexed exactly by the live roles.
The reader still uses the original installed catalogue. -/
def select :
    Parallel ((scheduled F choose raw verify state d policy).catalogue.view x v w z)
      (d.index (state v)) (F v w).cells (d.distances (state v)) (state v).1.level.val :=
  (scheduled F choose raw verify state d policy).select x v w (d.reserve (state v))
    X J C cut order z

theorem select_truthful (ω : Ω)
    (y : (select F choose raw verify x state d policy v w z X J C cut order).All)
    (j : d.Local (state v)) :
    let k := d.distances (state v)
    let h := (state v).1.level.val
    let read := fun b => ((F v w).gridAt k h j.val b).vector
      (policy v w (d.reserve (state v) j) b) ω
    (select F choose raw verify x state d policy v w z X J C cut order).truth ω y j =
      Draw.pairTruth (grid_at (F v w).cells k h j.val j.property.1 false)
        (grid_at (F v w).cells k h j.val j.property.1 true)
        (read false) (read true) (cut j false) (cut j true) (order j) (y j) :=
  (scheduled F choose raw verify state d policy).select_truthful x v w (d.reserve (state v))
    X J C cut order z ω y j

theorem not_live_kept (y : (select F choose raw verify x state d policy v w z X J C cut order).All)
    (u : Reserved (d.distances (state v)) (state v).1.level.val)
    (hu : ¬ d.live (state v) u.val) (a : Bool) :
    let t := scheduled F choose raw verify state d policy
    let loc := coordinate (F v w).cells (d.distances (state v)) (state v).1.level.val u.val a
    (select F choose raw verify x state d policy v w z X J C cut order).inputs
      (fun b i _ => t.other x v w z b i) loc.1 loc.2 y =
      ((((t.sites v w).frame.atLayer loc.1).atCell loc.2).rest z) := by
  apply (scheduled F choose raw verify state d policy).other_kept x v w (d.reserve (state v))
    X J C cut order z y u a
  rintro ⟨j,rfl⟩
  exact hu j.property

end Scheduled
end Supply
end
end IntervalSums.Upper.NamedKey.PatternRoles
