/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsPenalty
public import IntervalSums.MachineDyadicSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared input for pricing expanded transitions

A prepared instance stores the coordinate and query names alongside the
output of the dyadic table generator. All transitions use that same data.
The base graph separately supplies its original weights and descriptions
of the score functions.
-/
namespace IntervalSums.Machine.Words.Book
open CutGraph CutConstruct Dyadic Mass

def data {G C I D : Type} {n : ℕ} (Z : Rational.Input G C I D n)
    (ck : C → Tape) (key : I → Tape) (cs : List C) (qs : List I) (T : CutPaths.Tables C I) :=
  Frame.encode (table ck cs) (Frame.encode (table key qs)
    (Frame.encode (ticks Z.resolution)
      (Frame.encode (coords (prepared key Z.a Z.b Z.scale Z.lev) cs qs)
        (Generate.output qs cs (List.range (n+1)) T))))

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {I D G C : ι → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (C i)]
    {ds : (i : ι) → List (D i)} {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)}
    {ck : (i : ι) → C i → Tape} {key : (i : ι) → I i → Tape}
    {g : ι → ℕ → ℕ} {ε : ι → ℚ}
    {W : (i : ι) → Problem (G i) (C i) (I i) (D i) (n i)}

theorem prepare (hd : ∀ i, Order (ds i)) (hc : ∀ i, Order (cs i))
    (hq : ∀ i, Order (qs i)) (hk : ∀ i, Function.Injective (key i))
    (ha : ∀ i v, (W i).a v ≤ n i) (hb : ∀ i v, (W i).b v ≤ n i)
    (hcs : PT R x (fun i => table (ck i) (cs i)))
    (hqs : PT R x (fun i => table (key i) (qs i)))
    (hx : PT R x (fun i => argument (W i) (key i) (cs i) (qs i) (ds i) (g i) (ε i)))
    (hw : Bound R (fun i => 2^(CutSize.signedWidth (Fintype.card (I i)) (Fintype.card (C i))
      (g i (n i)) (ε i)))) :
    PT R x (fun i => data ((W i).prepare (g i (n i)) (ε i)) (ck i) (key i)
      (cs i) (qs i) (Dyadic.tables (W i) (g i) (ε i))) :=
  hcs.pair (hqs.pair (hx.comp (Dyadic.build (W := W) hd hc hq hk ha hb hx.output hw)))

theorem length (i : ι) (c : C i) (j : ℕ) :
    (Dyadic.tables (W i) (g i) (ε i) c j).length =
      2^CutSize.signedWidth (Fintype.card (I i)) (Fintype.card (C i)) (g i (n i)) (ε i) := by
  unfold Dyadic.tables CutConstruct.generate
  rw [CutTables.length_tables]
  rfl

end IntervalSums.Machine.Words.Book
