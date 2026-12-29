/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicQuery
public import IntervalSums.MachineWordsGenerate
public import IntervalSums.CutSizeSigned

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed tables from the original address and query data

The address rows supply signed coefficients. The cut map supplies one
slot index for each cut. The control builds the grouped tables directly
in the order of the rational solver. No ranks, query prices, levels,
counter tables or auxiliary arithmetic values occur on the input tape.
-/

namespace IntervalSums.Machine.Dyadic
open CutGraph CutConstruct Words.Mass CutDyadic

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape}
    {I D G C : ι → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (C i)]
    {ds : (i : ι) → List (D i)} {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)}
    {key : (i : ι) → I i → Tape}
    {g : ι → Nat → Nat} {ε : ι → Rat}
    {W : (i : ι) → Problem (G i) (C i) (I i) (D i) (n i)}

def tables {G C I D : Type} [Fintype I] [Fintype C] [Fintype D] [DecidableEq I]
    {n : Nat} (W : Problem G C I D n) (g : Nat → Nat) (ε : Rat) :=
  let Z := W.prepare (g n) ε
  CutConstruct.generate g n (height (g n)) Z.resolution Z.a Z.b Z.lev (Rational.weight Z) (ε/4)

theorem generate (hd : ∀ i, Order (ds i)) (hc : ∀ i, Order (cs i))
    (hq : ∀ i, Order (qs i)) (hk : ∀ i, Function.Injective (key i))
    (ha : ∀ i v, (W i).a v ≤ n i) (hb : ∀ i v, (W i).b v ≤ n i)
    (haddr : PT R x (fun i => table
      (address (key i) (W i).query (W i).cut (W i).w) (ds i)))
    (hs : PT R x (fun i => slotTable (n i) (g i)))
    (hraw : PT R x (fun i => coords (raw (key i) (W i).a (W i).b (W i).scale) (cs i) (qs i)))
    (he : PT R x (fun i => ratField (ε i)))
    (hw : Bound R (fun i => 2^(CutSize.signedWidth (Fintype.card (I i)) (Fintype.card (C i))
      (g i (n i)) (ε i)))) :
    PT R x (fun i => Words.Generate.output (qs i) (cs i) (List.range (n i+1))
      (tables (W i) (g i) (ε i))) := by
  let Z := fun i => (W i).prepare (g i (n i)) (ε i)
  have grouped := groups_pt (Z := Z) hd hk ha hb haddr hs hraw
  have hp := he.divRat (b := fun _ => 4) (PT.const he.input _)
  exact Words.Generate.pt (a := fun i => (W i).a) (b := fun i => (W i).b) (g := g)
    (n := n) (scale := fun i => (W i).scale) (ω := fun i => Rational.weight (Z i))
    hq hc grouped (lastSlot hs) he hp (slotValues hs) hw

end IntervalSums.Machine.Dyadic
