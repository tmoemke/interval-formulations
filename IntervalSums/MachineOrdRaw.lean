/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdRule
public import IntervalSums.MachineScalarRawGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordinary legality from the original scalar request

The decoder supplies the level, cuts, endpoints and truncated
distances. The input supplies all transition and contribution data.
-/
namespace IntervalSums.Machine.ScalarRaw
open Ordinary

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

abbrev Request.Vertex {S A I Z : Type} {n : ℕ} (p : Request S A I Z n) :=
  State n p.cache.height (Enumerate.bits p.ε) S

abbrev Request.Base {S A I Z : Type} {n : ℕ} (p : Request S A I Z n) :=
  p.Vertex × Move n A × Flow.Branch p.Vertex

theorem ordRule {t : (i : ι) → (p i).Base}
    (h : PT R x (fun i => (p i).input))
    (hb : PT R x (fun i => Catalog.base (p i).sk (p i).ak (t i))) :
    TestsPT R x (fun i => Rule (p i).P (p i).units
      ((((p i).ε/2/8):ℚ):ℝ) (t i).1 (t i).2.1 (t i).2.2) :=
  PT.ordRule (fun i => (p i).sk_inj) (fun i => (p i).ak_inj)
    (ordTransitions h) (increments h) (delta h) (digits h).countNat hb

theorem ordRoot {s : (i : ι) → (p i).Vertex}
    (h : PT R x (fun i => (p i).input))
    (hs : PT R x (fun i => Catalog.state (p i).sk (s i))) :
    TestsPT R x (fun i => (Ordinary.grammar (p i).P (p i).units
      ((((p i).ε/2/8):ℚ):ℝ) (p i).cache.height (Enumerate.bits (p i).ε)).root (s i)) :=
  PT.ordRoot (X := fun i => (p i).units) (d := fun i => (p i).ε/2/8)
    (fun i => (p i).sk_inj) (ordEnds h) (horizon h) (height h).countNat hs

end IntervalSums.Machine.ScalarRaw
