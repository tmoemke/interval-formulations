/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicSource
public import IntervalSums.MachineWordsLookup
public import IntervalSums.MachinePathNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both rational score arguments at a cut

A scaled count is decoded as a binary integer, multiplied by its
dyadic stride and divided by the query scale. Both lower and upper
clipping use exact signed comparisons. The two sides of the query
remain paired in a single record.
-/

namespace IntervalSums.Machine.Dyadic
open CutGraph CutLocal CutPaths

variable {ι : Type} {R n u B j t r a b : ι → Nat} {s : ι → Rat} {x : ι → Tape}

theorem clipped (ht : PT R x (fun i => ticks (t i)))
    (hr : PT R x (fun i => ticks (r i)))
    (hs : PT R x (fun i => ratField (s i))) (ha : PT R x (fun i => ticks (a i))) :
    PT R x (fun i => ratField (min 1 (max 0
      (((2^(t i-r i)*a i:Nat):Rat) / s i)))) :=
  (((Words.Threshold.tick_sub ht hr).powTwo.mulNat ha.countNat).natRat.divRat hs).clampRat

def arguments {C : Type} (v : C × Bool → Rat) (c : C) :=
  Frame.encode (ratField (v (c,false))) (ratField (v (c,true)))

variable {I C D G : ι → Type} {Z : (i : ι) → Rational.Input (G i) (C i) (I i) (D i) (n i)}
    {T : (i : ι) → CutPaths.Tables (C i) (I i)}
    {v : (i : ι) → CutLocal.State (C i) (u i) (B i)}
    {d : (i : ι) → D i} {c : (i : ι) → C i}


theorem pairArguments
    (ht : PT R x (fun i => ticks ((Z i).lev (c i) ((Z i).query (d i)))))
    (hr : PT R x (fun i => ticks (Z i).resolution))
    (hs : PT R x (fun i => ratField ((Z i).scale (c i) ((Z i).query (d i)))))
    (hp : PT R x (fun i => Words.Tables.row (CutLocal.entry (T i) (j i) (v i) (c i))
      ((Z i).query (d i)))) :
    PT R x (fun i => arguments (Rational.coordinates (Z i) (T i) (j i) (v i) (d i)) (c i)) := by
  unfold Words.Tables.row at hp
  exact (clipped ht hr hs hp.left).pair (clipped ht hr hs hp.right)

theorem inCube {G C I D : Type} {n u B : Nat} (Z : Rational.Input G C I D n)
    (T : CutPaths.Tables C I) (j : Nat) (v : State C u B) (d : D) (p : C × Bool) :
    Rational.coordinates Z T j v d p ∈ Set.Icc (0:Rat) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩


variable {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)}
    {ck : (i : ι) → C i → Tape} {key : (i : ι) → I i → Tape}

theorem oneArgument
    (hc : ∀ i, Words.Mass.Order (cs i)) (hq : ∀ i, Words.Mass.Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i))) (hj' : ∀ i, j i ≤ n i)
    (hr : PT R x (fun i => ticks (Z i).resolution))
    (hcname : PT R x (fun i => table (ck i) (cs i)))
    (hqname : PT R x (fun i => table (key i) (qs i)))
    (hx : PT R x (fun i => key i ((Z i).query (d i))))
    (hv : PT R x (fun i => Path.Counter.stateName (cs i) (v i)))
    (hp : PT R x (fun i => coords
      (prepared (key i) (Z i).a (Z i).b (Z i).scale (Z i).lev) (cs i) (qs i)))
    (ht : PT R x (fun i => Words.Generate.output (qs i) (cs i)
      (List.range (n i+1)) (T i)))
    (hy : PT R x (fun i => ck i (c i))) :
    PT R x (fun i => arguments (Rational.coordinates (Z i) (T i) (j i) (v i) (d i)) (c i)) := by
  unfold coords at hp
  unfold Path.Counter.stateName at hv
  have state := hv.indirect hcname hy hck (fun i => (hc i).complete _)
  have coord := hp.indirect hcname hy hck (fun i => (hc i).complete _)
  have row := coord.indirect hqname hx hk (fun i => (hq i).complete _)
  unfold prepared at row
  have arg := row.right.right.right
  have pair := Words.Lookup.entry (v := v) ht hcname hy hck (fun i => (hc i).complete _) hj hj'
    state.right (fun i => hl i _ _) hqname hx hk (fun i => (hq i).complete _)
  exact pairArguments (Z := Z) (d := d) (c := c) (v := v) (T := T) (j := j)
    arg.right hr arg.left pair

/-- Read every coordinate of one score input from the prepared tables. -/
theorem vectorArguments
    (hc : ∀ i, Words.Mass.Order (cs i)) (hq : ∀ i, Words.Mass.Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i))) (hj' : ∀ i, j i ≤ n i)
    (hr : PT R x (fun i => ticks (Z i).resolution))
    (hcname : PT R x (fun i => table (ck i) (cs i)))
    (hqname : PT R x (fun i => table (key i) (qs i)))
    (hx : PT R x (fun i => key i ((Z i).query (d i))))
    (hv : PT R x (fun i => Path.Counter.stateName (cs i) (v i)))
    (hp : PT R x (fun i => coords
      (prepared (key i) (Z i).a (Z i).b (Z i).scale (Z i).lev) (cs i) (qs i)))
    (ht : PT R x (fun i => Words.Generate.output (qs i) (cs i)
      (List.range (n i+1)) (T i))) :
    PT R x (fun i => table (arguments
      (Rational.coordinates (Z i) (T i) (j i) (v i) (d i))) (cs i)) := by
  let idx := fun s : StepIndex cs => s.1
  have z := hcname.localInput
  have res := oneArgument (Z := fun s => Z (idx s)) (d := fun s => d (idx s))
    (c := record cs) (v := fun s => v (idx s)) (T := fun s => T (idx s))
    (j := fun s => j (idx s)) (fun s => hc s.1) (fun s => hq s.1)
    (fun s => hck s.1) (fun s => hk s.1) (fun s => hl s.1)
    (z.right.comp (hj.pull idx)) (fun s => hj' s.1) (z.right.comp (hr.pull idx))
    (z.right.comp (hcname.pull idx)) (z.right.comp (hqname.pull idx))
    (z.right.comp (hx.pull idx)) (z.right.comp (hv.pull idx))
    (z.right.comp (hp.pull idx)) (z.right.comp (ht.pull idx)) z.left
  exact hcname.tabulate _ res

end IntervalSums.Machine.Dyadic
