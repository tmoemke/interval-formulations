/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceInstall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Selecting computations in a fixed installed catalogue

An embedding chooses which paired grids are requested. Only those
computations need address types, slot orders or draws. The section,
headers, transcript and physical coordinates are those of the original
installation. Every omitted coordinate retains its cell's own input.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Installation
open Classical Flow GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V R : Type} (d : Installation n m P r e Ω V)
    [DecidableEq V] (x : Ω → Flow.Tree V) (v : V) (w : Context n m P r)
    (ρ : R ↪ (d.sites v w).R) (X I C : R → Type)
    (cut : ∀ j, Bool → X j → ℝ)
    (order : ∀ j, let a := (d.sites v w).roles (ρ j)
      (I j ⊕ C j) ≃ Fin (slots (q (d.sites v w).distance (d.sites v w).h a) a.1.val a.2.2.val))
    (z : (d.sites v w).watch.Transcript)

def select :
    Parallel (d.catalogue.view x v w z) (ρ.trans (d.sites v w).roles) (d.sites v w).cells
      (d.sites v w).distance (d.sites v w).h where
  active j := (d.sites v w).orig.active (ρ j)
  ord j a := ((d.sites v w).orig.fits (d.sites v w).cells
    ((d.sites v w).watch.background (d.sites v w).fallback) (ρ j) a z).1
  allow j a := ((d.sites v w).orig.fits (d.sites v w).cells
    ((d.sites v w).watch.background (d.sites v w).fallback) (ρ j) a z).2
  X := X
  I := I
  C := C
  cut := cut
  order := order

theorem select_truthful (ω : Ω) (y : (d.select x v w ρ X I C cut order z).All) (j : R) :
    let a := (d.sites v w).orig
    (d.select x v w ρ X I C cut order z).truth ω y j =
      Draw.pairTruth (grid_at (d.sites v w).cells _ _ _ (a.active (ρ j)) false)
        (grid_at (d.sites v w).cells _ _ _ (a.active (ρ j)) true)
        ((a.data (ρ j) false).vector (a.policy (ρ j) false) ω)
        ((a.data (ρ j) true).vector (a.policy (ρ j) true) ω)
        (cut j false) (cut j true) (order j) (y j) := by
  let s := d.sites v w
  have he (b : Bool) : Parallel.values (s := d.catalogue.view x v w z)
      (roles := ρ.trans s.roles) (c := s.cells) (k := s.distance) (h := s.h) j b ω =
      (s.orig.data (ρ j) b).vector (s.orig.policy (ρ j) b) ω :=
    s.orig.value s.cells (s.watch.background s.fallback) (ρ j) b z ω
  dsimp only
  rw [Parallel.truth,he,he]
  rfl

theorem other_kept (y : (d.select x v w ρ X I C cut order z).All)
    (i : (d.sites v w).R) (a : Bool) (hi : i ∉ Set.range ρ) :
    let s := d.sites v w
    let loc := coordinate s.cells s.distance s.h (s.roles i) a
    (d.select x v w ρ X I C cut order z).inputs (fun b u _ => d.other x v w z b u)
      loc.1 loc.2 y = (((s.frame.atLayer loc.1).atCell loc.2).rest z) := by
  apply Parallel.other_kept
  intro j b he
  exact hi ⟨j,(d.sites v w).roles.injective (coordinate_inj he).1⟩

end
end IntervalSums.Upper.NamedKey.PatternRoles.Installation
