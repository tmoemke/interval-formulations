/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchStart
public import IntervalSums.SourceTurn
public import IntervalSums.PairLengths
public import IntervalSums.PatternRolesStable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Installing simultaneous computations in the common layout

A site specifies the active roles and original verification occurrences
at one ordinary tuple, short header and seed. The address and slot types
are chosen later. The raw input remains available to terminal tests.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V : Type}

structure Site (m P e : ℕ) (Ω : Type) where
  R : Type
  roles : R ↪ Role m
  distance : Distance m
  h : ℕ
  orig : Origins P Ω roles distance h
  Y : Type
  watch : Watch m e P Ω Y
  fallback : PhysicalHeaders m
  cells : Fin 16 ↪ Fin e

def Site.frame (s : Site m P e Ω) := watched s.watch s.fallback s.orig s.cells

def Site.finite (s : Site m P e Ω) : Fintype s.R :=
  Fintype.ofInjective s.roles s.roles.injective

structure Installation (n m P r e : ℕ) (Ω V : Type) where
  choose : Ω → V → Headers n m P r
  sites : V → Context n m P r → Site m P e Ω
  raw : V → Context n m P r → Fin e → Raw n m P r Ω

namespace Installation
variable (d : Installation n m P r e Ω V)

def catalogue : CatalogueData n m P r e Ω V :=
  ⟨d.choose,fun v w => (d.sites v w).frame,d.raw⟩

variable [DecidableEq V] (x : Ω → Flow.Tree V) (v : V) (w : Context n m P r)
    (X I C : (d.sites v w).R → Type)
    (cut : ∀ j, Bool → X j → ℝ)
    (order : ∀ j, let a := (d.sites v w).roles j
      (I j ⊕ C j) ≃ Fin (slots (q (d.sites v w).distance (d.sites v w).h a) a.1.val a.2.2.val))

def simultaneous (z : (d.sites v w).watch.Transcript) :
    Parallel (d.catalogue.view x v w z) (d.sites v w).roles (d.sites v w).cells
      (d.sites v w).distance (d.sites v w).h where
  active := (d.sites v w).orig.active
  ord j a := ((d.sites v w).orig.fits (d.sites v w).cells
    ((d.sites v w).watch.background (d.sites v w).fallback) j a z).1
  allow j a := ((d.sites v w).orig.fits (d.sites v w).cells
    ((d.sites v w).watch.background (d.sites v w).fallback) j a z).2
  X := X
  I := I
  C := C
  cut := cut
  order := order

def other (z : (d.sites v w).watch.Transcript) (b : Fin e) (j : Source m) :
    (d.catalogue.view x v w z).At b j :=
  (((d.sites v w).frame.atLayer b).atCell j).rest z

theorem truthful (z : (d.sites v w).watch.Transcript) (ω : Ω)
    (y : (d.simultaneous x v w X I C cut order z).All) (j : (d.sites v w).R) :
    let a := (d.sites v w).orig
    (d.simultaneous x v w X I C cut order z).truth ω y j =
      Draw.pairTruth (grid_at (d.sites v w).cells _ _ _ (a.active j) false)
        (grid_at (d.sites v w).cells _ _ _ (a.active j) true)
        ((a.data j false).vector (a.policy j false) ω)
        ((a.data j true).vector (a.policy j true) ω)
        (cut j false) (cut j true) (order j) (y j) :=
  (d.sites v w).orig.truth (d.sites v w).cells
    ((d.sites v w).watch.background (d.sites v w).fallback)
    (d.catalogue.gate x v w) (fun _ => w) X I C cut order z ω y j

end Installation

namespace Installation

variable (d : Installation n m P r e Ω V)
    (verify : ∀ v w, (d.sites v w).Y → Policy)
    (search : ∀ v w, (d.sites v w).R → Bool → Policy)

/-- Change every search rule in the same fixed set of occurrences. -/
def withPolicies : Installation n m P r e Ω V where
  choose := d.choose
  raw := d.raw
  sites v w := { d.sites v w with
    watch := { (d.sites v w).watch with policy := verify v w }
    orig := { (d.sites v w).orig with policy := search v w } }

theorem same_layout [DecidableEq V] (x : Ω → Flow.Tree V) :
    d.catalogue.layout x = (d.withPolicies verify search).catalogue.layout x := by
  refine CatalogueData.layout_eq (d := d.catalogue) (d' := (d.withPolicies verify search).catalogue) x rfl rfl ?_
  intro v w b
  let s := d.sites v w
  exact s.watch.same_atLayer (verify v w) s.fallback s.orig (search v w) s.cells b

end Installation
end
end IntervalSums.Upper.NamedKey.PatternRoles
