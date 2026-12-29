/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicWeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Preparing the rational counter instance

The raw table gives only query names, endpoints and scales in each
coordinate. Query prices are calculated from the address table. The
slot map is shared by all coordinates. Its values at both endpoints
are read by binary key. Separate output records retain the original
endpoints, scales and computed levels used in payoff evaluation.
-/

namespace IntervalSums.Machine.Dyadic
open CutGraph CutConstruct Words.Mass

section Records
variable {C I : Type}

def raw (key : I → Tape) (a b : I → Nat) (scale : C → I → Rat) (c : C) (v : I) :=
  Frame.encode (key v) (Frame.encode (field (a v))
    (Frame.encode (field (b v)) (ratField (scale c v))))

def grouped (ω : I → Rat) (a b : I → Nat) (scale : C → I → Rat)
    (g : Nat → Nat) (c : C) (v : I) :=
  Frame.encode (ratField (ω v)) (Frame.encode (ratField (scale c v))
    (Frame.encode (field (g (a v))) (field (g (b v)))))

def prepared (key : I → Tape) (a b : I → Nat) (scale : C → I → Rat)
    (lev : C → I → Nat) (c : C) (v : I) :=
  Frame.encode (key v) (Frame.encode (field (a v)) (Frame.encode (field (b v))
    (Frame.encode (ratField (scale c v)) (ticks (lev c v)))))

def coords (e : C → I → Tape) (cs : List C) (qs : List I) :=
  table (fun c => table (e c) qs) cs

end Records

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape}
    {I D G C : ι → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    {ds : (i : ι) → List (D i)} {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)}
    {key : (i : ι) → I i → Tape}
    {c : (i : ι) → C i} {g : ι → Nat → Nat}
    {Z : (i : ι) → Rational.Input (G i) (C i) (I i) (D i) (n i)}


theorem grouped_pt (hd : ∀ i, Order (ds i)) (hk : ∀ i, Function.Injective (key i))
    (ha : ∀ i v, (Z i).a v ≤ n i) (hb : ∀ i v, (Z i).b v ≤ n i)
    (haddr : PT R x (fun i => table
      (address (key i) (Z i).query (Z i).cut (Z i).w) (ds i)))
    (hs : PT R x (fun i => slotTable (n i) (g i)))
    (hq : PT R x (fun i => table (raw (key i) (Z i).a (Z i).b (Z i).scale (c i)) (qs i))) :
    PT R x (fun i => table
      (grouped (Rational.weight (Z i)) (Z i).a (Z i).b (Z i).scale (g i) (c i)) (qs i)) := by
  let idx := fun j : StepIndex qs => j.1
  have z := hq.localInput
  have r := z.left
  unfold raw at r
  have hw := weight (Z := fun j => Z j.1) (q := record qs) (fun j => hd j.1)
    (fun j => hk j.1) (z.right.comp (haddr.pull idx)) r.left
  have hp := z.right.comp (hs.pull idx)
  have hl := slot hp r.right.left (fun j => ha j.1 (record qs j))
  have hr := slot hp r.right.right.left (fun j => hb j.1 (record qs j))
  exact hq.tabulate _ (hw.pair (r.right.right.right.pair (hl.pair hr)))

theorem groups_pt (hd : ∀ i, Order (ds i)) (hk : ∀ i, Function.Injective (key i))
    (ha : ∀ i v, (Z i).a v ≤ n i) (hb : ∀ i v, (Z i).b v ≤ n i)
    (haddr : PT R x (fun i => table
      (address (key i) (Z i).query (Z i).cut (Z i).w) (ds i)))
    (hs : PT R x (fun i => slotTable (n i) (g i)))
    (hq : PT R x (fun i => coords (raw (key i) (Z i).a (Z i).b (Z i).scale) (cs i) (qs i))) :
    PT R x (fun i => coords
      (grouped (Rational.weight (Z i)) (Z i).a (Z i).b (Z i).scale (g i)) (cs i) (qs i)) := by
  let idx := fun j : StepIndex cs => j.1
  unfold coords at *
  have z := hq.localInput
  exact hq.tabulate _ (grouped_pt (Z := fun j => Z j.1) (c := record cs)
    (fun j => hd j.1) (fun j => hk j.1) (fun j => ha j.1) (fun j => hb j.1)
    (z.right.comp (haddr.pull idx)) (z.right.comp (hs.pull idx)) z.left)


variable {W : (i : ι) → Problem (G i) (C i) (I i) (D i) (n i)}
    {u : ι → Nat} {ε : ι → Rat}

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] in
theorem prepareCoord (hu : PT R x (fun i => field (u i)))
    (hq : PT R x (fun i => table
      (raw (key i) (W i).a (W i).b (W i).scale (c i)) (qs i))) :
    PT R x (fun i => table
      (prepared (key i) (W i).a (W i).b (W i).scale ((W i).prepare (u i) (ε i)).lev
        (c i)) (qs i)) := by
  let idx := fun j : StepIndex qs => j.1
  have z := hq.localInput
  have r := z.left
  unfold raw at r
  have s := r.right.right.right
  have t := (z.right.comp (hu.pull idx)).cutLevel s
  exact hq.tabulate _ (r.left.pair (r.right.left.pair (r.right.right.left.pair (s.pair t))))

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] in
theorem prepareAll (hu : PT R x (fun i => field (u i)))
    (hq : PT R x (fun i => coords (raw (key i) (W i).a (W i).b (W i).scale) (cs i) (qs i))) :
    PT R x (fun i => coords
      (prepared (key i) (W i).a (W i).b (W i).scale ((W i).prepare (u i) (ε i)).lev)
        (cs i) (qs i)) := by
  let idx := fun j : StepIndex cs => j.1
  unfold coords at *
  have z := hq.localInput
  exact hq.tabulate _ (prepareCoord (W := fun j => W j.1) (c := record cs)
    (ε := fun j => ε j.1) (z.right.comp (hu.pull idx)) z.left)

end IntervalSums.Machine.Dyadic
