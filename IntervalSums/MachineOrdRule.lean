/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing ordinary rules on all move and branch combinations
-/
namespace IntervalSums.Machine
open Catalog Ordinary

variable {ι : Type} {R n H D : ι → ℕ} {x y : ι → Tape}
    {A S : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {m : (i : ι) → Move (n i) (A i)}
    {b : (i : ι) → Flow.Branch (S i)}
open Enumerate (Input)
open OrdPT ScalePT

variable {I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {d : ι → ℚ}
    {ss : (i : ι) → Input (S i)} {as : (i : ι) → Input (A i)}
    {j : (i : ι) → Fin (n i)} {a : (i : ι) → A i}
    {v u : (i : ι) → State (n i) (H i) (D i) (S i)}

variable {k : (i : ι) → Flow.Branch (State (n i) (H i) (D i) (S i))}

theorem PT.ordAllowed (he : ∀ i, Function.Injective (e i))
    (hf : ∀ i, Function.Injective (f i))
    (ht : PT R x (fun i => transitions (P i) (e i) (f i) (ss i) (as i)))
    (hx : PT R x (fun i => increments (X i) (f i) (as i)))
    (hd : PT R x (fun i => ratField (d i)))
    (hD : PT R x (fun i => field (D i)))
    (hs : PT R x (fun i => state (e i) (s i)))
    (hm : PT R x (fun i => action (f i) (m i)))
    (hb : PT R x (fun i => branch (state (e i)) (k i))) :
    TestsPT R x (fun i => Enumerate.allowed (P i) (X i) (d i) (s i) (m i) (k i)) := by
  apply hm.byMove
  · intro κ ix em
    apply (hb.pull ix).byBranch
    · intro κ' f eb
      let g := ix ∘ f
      exact (PT.ordStop (fun i => P (g i)) (fun i => X (g i)) (d ∘ g)
        (fun i => he (g i)) (hs.pull g)).iffBit (fun i => by
          simp only [Function.comp_apply,em,eb,g])
    · intro κ' f v eb hv
      exact PT.falseBit hv.input (fun i => by simp [em,eb,Enumerate.allowed])
    · intro κ' f v u eb hv hu
      exact PT.falseBit hv.input (fun i => by simp [em,eb,Enumerate.allowed])
  · intro κ ix em
    apply (hb.pull ix).byBranch
    · intro κ' f eb
      exact PT.falseBit (ht.input.pull (ix ∘ f)) (fun i => by simp [em,eb,Enumerate.allowed])
    · intro κ' f v eb hv
      let g := ix ∘ f
      exact (PT.ordLift (fun i => P (g i)) (fun i => X (g i)) (d ∘ g)
        (fun i => he (g i)) (hs.pull g) hv (hD.pull g)).1.iffBit (fun i => by
          simp only [Function.comp_apply,em,eb,g])
    · intro κ' f v u eb hv hu
      exact PT.falseBit hv.input (fun i => by simp [em,eb,Enumerate.allowed])
  · intro κ ix em
    apply (hb.pull ix).byBranch
    · intro κ' f eb
      exact PT.falseBit (ht.input.pull (ix ∘ f)) (fun i => by simp [em,eb,Enumerate.allowed])
    · intro κ' f v eb hv
      let g := ix ∘ f
      exact (PT.ordLift (fun i => P (g i)) (fun i => X (g i)) (d ∘ g)
        (fun i => he (g i)) (hs.pull g) hv (hD.pull g)).2.iffBit (fun i => by
          simp only [Function.comp_apply,em,eb,g])
    · intro κ' f v u eb hv hu
      exact PT.falseBit hv.input (fun i => by simp [em,eb,Enumerate.allowed])
  · intro κ ix j a em hj ha
    apply (hb.pull ix).byBranch
    · intro κ' f eb
      exact PT.falseBit (hj.input.pull f) (fun i => by simp [em,eb,Enumerate.allowed])
    · intro κ' f v eb hv
      let g := ix ∘ f
      exact (PT.ordStep (d ∘ g) (fun i => he (g i)) (fun i => hf (g i))
        (ht.pull g) (hx.pull g) (hs.pull g) hv (hj.pull f) (ha.pull f)).iffBit
          (fun i => by simp only [Function.comp_apply,em,eb,g])
    · intro κ' f v u eb hv hu
      let g := ix ∘ f
      exact (PT.ordSplit (fun i => he (g i)) (fun i => hf (g i))
        (ht.pull g) (hx.pull g) (hd.pull g) (hs.pull g) hv hu (hj.pull f) (ha.pull f)).iffBit
          (fun i => by simp only [Function.comp_apply,em,eb,g])

theorem PT.ordRule {t : (i : ι) → State (n i) (H i) (D i) (S i) × Move (n i) (A i) ×
      Flow.Branch (State (n i) (H i) (D i) (S i))}
    (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (ht : PT R x (fun i => transitions (P i) (e i) (f i) (ss i) (as i)))
    (hx : PT R x (fun i => increments (X i) (f i) (as i)))
    (hd : PT R x (fun i => ratField (d i)))
    (hD : PT R x (fun i => field (D i)))
    (hb : PT R x (fun i => Catalog.base (e i) (f i) (t i))) :
    TestsPT R x (fun i => Rule (P i) (X i) (d i) (t i).1 (t i).2.1 (t i).2.2) := by
  unfold base pairKey at hb
  exact (PT.ordAllowed he hf ht hx hd hD hb.left hb.right.left hb.right.right).iffBit
    (fun _ => Enumerate.allowed_iff ..)

end IntervalSums.Machine
