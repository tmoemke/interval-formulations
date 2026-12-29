/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceScope
public import IntervalSums.PairWire

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An overlapping verification and target computation

Four physical layers suffice for two verification transcripts and
two new grids, even if both arguments come from the same source.
The two grid readings are made on a single address draw. The
verification context is uniquely selected before any address is read.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Finset Classical Labels Labels.Multi Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band Draw Flow Flow.System Origin
noncomputable section

set_option synthInstance.maxSize 2048

attribute [local instance] Policy.fin

variable {m P n r d t l : ℕ} {Ω X I C : Type} {k k' : Fin (Full.cap m)}
  (A : Origin P Ω k) (B : Origin P Ω k') (p p' : Policy)
  (s : Scope k) (s' : Scope k') (ht : t ≤ d) (hl : l ≤ d)
  (ha : d ≤ m-k.val/2) (hb : d ≤ m-k'.val/2)

abbrev Data := A.Trace s × B.Trace s'

def selected (ω : Ω) : Data A B s s' := (A.scan p s ω,B.scan p' s' ω)

def layers : Fin 4 → Layer m P Ω (Data A B s s') :=
  Fin.cons (A.grid p ht hl ha) (Fin.cons (B.grid p' ht hl hb)
    (Fin.cons (A.watched p s Prod.fst) (Fin.cons (B.watched p' s' Prod.snd) Fin.elim0)))

private theorem four (f : Fin 4 → ℝ) :
    ∏ i, f i = f 0 * (f 1 * (f 2 * f 3)) := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

private theorem indicator {Y W : Type} [DecidableEq Y] [DecidableEq W] [DecidableEq (Y × W)]
    (v : Y) (w : W) (z : Y × W) :
    (1:ℝ) * (1 * ((if v = z.1 then 1 else 0) * (if w = z.2 then 1 else 0))) =
      if z = (v,w) then 1 else 0 := by
  rcases z with ⟨a,b⟩
  by_cases hv : v = a <;> by_cases hw : w = b <;>
    simp [hv,hw,eq_comm]

theorem mass (z : Data A B s s') (ω : Ω) :
    (∏ b, (layers A B p p' s s' ht hl ha hb b).weight z ω) =
      if z = selected A B p p' s s' ω then 1 else 0 := by
  rw [four]
  change (A.grid p ht hl ha).weight z ω * ((B.grid p' ht hl hb).weight z ω *
    ((A.watched p s Prod.fst).weight z ω * (B.watched p' s' Prod.snd).weight z ω)) = _
  rw [grid_mass,grid_mass,watched_mass,watched_mass]
  exact indicator (A.scan p s ω) (B.scan p' s' ω) z

variable (gate : Ω → Prop) (header : Fin 4 → Context n m P r)
    (cut cut' : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots (2^d) t l))

def batch (z : Data A B s s') :=
  Layer.pair gate (layers A B p p' s s' ht hl ha hb) header 0 1
    (site k ht hl ha) (site k' ht hl hb)
    (fun h => absurd (congrArg Prod.fst h) (by decide : (0 : Fin 4) ≠ 1))
    (Grid.dyadic hl ha) (Grid.dyadic hl hb)
    (A.fits p ht hl ha) (B.fits p' ht hl hb) cut cut' u z

theorem batch_mass (z : Data A B s s') (ω : Ω) :
    (batch A B p p' s s' ht hl ha hb gate header cut cut' u z).view.mass ω =
      if gate ω ∧ z = selected A B p p' s s' ω then 1 else 0 := by
  change (Layer.view gate (layers A B p p' s s' ht hl ha hb) header z).mass ω = _
  rw [Layer.view_mass,mass]
  by_cases h : gate ω <;> simp only [h,true_and,false_and,if_true,if_false]

def label (ω : Ω) :=
  pairCode (Grid.dyadic hl ha) (Grid.dyadic hl hb) (A.vector p ω) (B.vector p' ω) cut cut'

theorem batch_code (z : Data A B s s') (ω : Ω) :
    (batch A B p p' s s' ht hl ha hb gate header cut cut' u z).code ω =
      label A B p p' hl ha hb cut cut' ω := by
  exact congrArg₂ (fun x y => pairCode (Grid.dyadic hl ha) (Grid.dyadic hl hb) x y cut cut')
    (A.grid_value p ht hl ha z ω) (B.grid_value p' ht hl hb z ω)

end
end IntervalSums.Upper.NamedKey.GridFit.Target
