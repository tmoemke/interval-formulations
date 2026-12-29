/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleBasic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Products and rational multiples of individual readers -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

variable {V : ι → Type} {B : (i : ι) → Automaton (T i) (V i)}

theorem Prepared.tensor (ha : Prepared R x e A) (hb : Prepared R x e B) :
    Prepared R x e (fun i => (A i).tensor (B i)) := by
  obtain ⟨q,f,h⟩ := ha
  obtain ⟨r,g',g⟩ := hb
  refine ⟨fun i => prodOrder (q i) (r i),fun i => pairKey (f i) (g' i),?_⟩
  constructor
  · exact fun i => Catalog.pair_inj (h.inj i) (g.inj i)
  · exact h.states.depProduct g.states
  · intro κ ix y q hy hq
    unfold pairKey at hq
    exact (h.final ix y _ hy hq.left).mulRat
      (g.final ix y _ hy hq.right)
  · intro κ ix y t q hy ht hq
    unfold pairKey at hq
    exact (h.leaf ix y t _ hy ht hq.left).mulRat
      (g.leaf ix y t _ hy ht hq.right)
  · intro κ ix y t q a hy ht hq ha
    unfold pairKey at hq ha
    exact (h.unary ix y t _ _ hy ht hq.left ha.left).mulRat
      (g.unary ix y t _ _ hy ht hq.right ha.right)
  · intro κ ix y t q a b hy ht hq ha hb
    unfold pairKey at hq ha hb
    exact (h.split ix y t _ _ _ hy ht hq.left ha.left hb.left).mulRat
      (g.split ix y t _ _ _ hy ht hq.right ha.right hb.right)

theorem Prepared.scale {r : ι → ℚ} (ha : Prepared R x e A)
    (hr : PT R x (fun i => ratField (r i))) :
    Prepared R x e (fun i => (A i).scale (r i)) := by
  obtain ⟨q,f,h⟩ := ha
  refine ⟨q,f,?_⟩
  exact {
    inj := h.inj
    states := h.states
    final := fun ix y s hy hs => (hy.comp (hr.pull ix)).mulRat (h.final ix y s hy hs)
    leaf := h.leaf
    unary := h.unary
    split := h.split }

end IntervalSums.Machine.Single
