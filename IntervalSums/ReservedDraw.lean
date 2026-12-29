/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceSelect
public import IntervalSums.SourceReserve
public import IntervalSums.PairLengths
public import IntervalSums.PatternRolesRealize
public import IntervalSums.ListEnvelope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous paired draws on all reserved roles

The physical installation fixes both grid positions of every role.
We take the copied and fresh lengths in their canonical order and
use the same address type throughout. Each port can independently hide
its own list without changing the paired draw or the installed tests.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow Flow.System GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V Z : Type}

attribute [scoped instance] Lengths.enough

scoped instance (priority := low) siteFinite (s : Site m P e Ω) : Fintype s.R := s.finite

namespace Site
variable (s : Site m P e Ω)

abbrev chosen (j : s.R) :=
  Lengths.Chosen (q s.distance s.h (s.roles j)) (s.roles j).1.val (s.roles j).2.2.val

abbrev fresh (j : s.R) :=
  Lengths.Fresh (q s.distance s.h (s.roles j)) (s.roles j).1.val (s.roles j).2.2.val

abbrev order (j : s.R) :=
  Lengths.order (q s.distance s.h (s.roles j)) (s.roles j).1.val (s.roles j).2.2.val

abbrev marked (cut : s.R → Bool → Option Z → ℝ) (ω : Ω) (j : s.R) :=
  Draw.pairCode (grid_at s.cells _ _ _ (s.orig.active j) false)
    (grid_at s.cells _ _ _ (s.orig.active j) true)
    ((s.orig.data j false).vector (s.orig.policy j false) ω)
    ((s.orig.data j true).vector (s.orig.policy j true) ω)
    (cut j false) (cut j true)

end Site

namespace Installation
variable (A : Installation n m P r e Ω V)
    [DecidableEq V] (x : Ω → Flow.Tree V) (v : V) (w : Context n m P r)
    (cut : (A.sites v w).R → Bool → Option Z → ℝ)
    (z : (A.sites v w).watch.Transcript)

/-- The selected parallel computation, with the three type fields
exposed so that the finite instances reduce to those for options and
finite ordinals. -/
abbrev reservedDraw :
    Parallel (A.catalogue.view x v w z) (A.sites v w).roles (A.sites v w).cells
      (A.sites v w).distance (A.sites v w).h :=
  let s := A.sites v w
  let p := A.select x v w (Function.Embedding.refl _) (fun _ => Option Z)
    s.chosen s.fresh cut s.order z
  { p with X := fun _ => Option Z, I := s.chosen, C := s.fresh }

variable (ω : Ω) (j : (A.sites v w).R) (gate : Port → Bool)

theorem reserved_code :
    (A.reservedDraw x v w cut z).code ω j = (A.sites v w).marked cut ω j := by
  let s := A.sites v w
  have he (b : Bool) : Parallel.values (s := A.catalogue.view x v w z)
      (roles := s.roles) (c := s.cells) (k := s.distance) (h := s.h) j b ω =
      (s.orig.data j b).vector (s.orig.policy j b) ω :=
    s.orig.value s.cells (s.watch.background s.fallback) j b z ω
  rw [Parallel.code,he,he]
  rfl

abbrev reservedStore : (A.reservedDraw x v w cut z).Storage j (Envelope m (Option Z)) :=
  let s := A.sites v w
  Envelope.store (common_le s.distance s.h (s.roles j))
    (Nat.le_of_lt_succ (s.roles j).2.2.isLt) (Nat.le_of_lt_succ (s.roles j).1.isLt)
    gate (s.order j)

section
variable (μ : Law Bool) (ν : Bool → Law (Option Z))

theorem reserved_incoming [Fintype Z] (hμ : μ.Normal) (hν : ∀ b, (ν b).Normal)
    (f : Envelope m (Option Z) → ℝ) :
    let s := A.sites v w
    ((A.reservedStore x v w cut z j gate).report μ ν
      ((A.reservedDraw x v w cut z).code ω j) .source).avg f =
      (Envelope.law (common_le s.distance s.h (s.roles j))
        (Nat.le_of_lt_succ (s.roles j).2.2.isLt) (s.roles j).1.isLt.le
        (gate .source) (μ.bind ν) (s.marked cut ω j)).avg f := by
  intro s
  rw [A.reserved_code]
  exact Envelope.incoming _ _ _ _ _ _ _ _ hμ hν f

theorem reserved_outgoing (b : Bool) (hν : ∀ b, (ν b).Normal) (f : Envelope m (Option Z) → ℝ) :
    let s := A.sites v w
    ((A.reservedStore x v w cut z j gate).report μ ν
      ((A.reservedDraw x v w cut z).code ω j) (Wire.side b)).avg f =
      (Envelope.law (common_le s.distance s.h (s.roles j))
        (Nat.le_of_lt_succ (s.roles j).2.2.isLt) (Nat.succ_le_succ (Nat.le_of_lt_succ (s.roles j).1.isLt))
        (gate (Wire.side b)) (ν b) (s.marked cut ω j)).avg f := by
  intro s
  rw [A.reserved_code]
  exact Envelope.outgoing _ _ _ _ _ _ _ _ b hν f

end

section
variable [Fintype Z] (μ : (A.sites v w).R → Law Bool)
    (ν : (A.sites v w).R → Bool → Law (Option Z))
    (hμ : ∀ i, (μ i).Normal) (hν : ∀ i b, (ν i b).Normal)

include hμ hν

theorem reserved_draw_incoming (f : Envelope m (Option Z) → ℝ) :
    let s := A.sites v w
    let p := A.reservedDraw x v w cut z
    let a := A.reservedStore x v w cut z j gate
    (p.draws μ ν j).avg (fun y => f (a.tag (p.pair ω j y) .source)) =
      (Envelope.law (common_le s.distance s.h (s.roles j))
        (Nat.le_of_lt_succ (s.roles j).2.2.isLt) (s.roles j).1.isLt.le
        (gate .source) ((μ j).bind (ν j)) (s.marked cut ω j)).avg f := by
  intro s p a
  exact (p.report_avg μ ν hμ hν ω j a .source f).trans
    (A.reserved_incoming x v w cut z ω j gate _ _ (hμ j) (hν j) f)

theorem reserved_draw_outgoing (b : Bool) (f : Envelope m (Option Z) → ℝ) :
    let s := A.sites v w
    let p := A.reservedDraw x v w cut z
    let a := A.reservedStore x v w cut z j gate
    (p.draws μ ν j).avg (fun y => f (a.tag (p.pair ω j y) (Wire.side b))) =
      (Envelope.law (common_le s.distance s.h (s.roles j))
        (Nat.le_of_lt_succ (s.roles j).2.2.isLt) (Nat.succ_le_succ (Nat.le_of_lt_succ (s.roles j).1.isLt))
        (gate (Wire.side b)) (ν j b) (s.marked cut ω j)).avg f := by
  intro s p a
  exact (p.report_avg μ ν hμ hν ω j a (Wire.side b) f).trans
    (A.reserved_outgoing x v w cut z ω j gate _ _ b (hν j) f)

end
end Installation
end
end IntervalSums.Upper.NamedKey.PatternRoles
