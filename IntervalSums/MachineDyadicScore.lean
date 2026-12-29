/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicClip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prices of signed scores on one expanded transition

A function description and the clipped vector are the entire input
to the evaluator. We assume a single polynomial-time evaluator on all
rational vectors in the unit cube. The proof pays for constructing each
argument and evaluating each function, including functions at other cuts.
Only addresses at the current cut contribute to the weighted sum.
-/

namespace IntervalSums.Machine.Dyadic
open CutGraph CutLocal CutPaths Words.Mass

variable {ι : Type} {R n u B j : ι → Nat} {x : ι → Tape} {I C D G : ι → Type}
    {Z : (i : ι) → Rational.Input (G i) (C i) (I i) (D i) (n i)}
    {ds : (i : ι) → List (D i)} {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)}
    {ck : (i : ι) → C i → Tape} {key : (i : ι) → I i → Tape}
    {code : (i : ι) → D i → G i → Tape}
    {T : (i : ι) → CutPaths.Tables (C i) (I i)}
    {v : (i : ι) → CutLocal.State (C i) (u i) (B i)}
    {e : (i : ι) → G i}

abbrev Job (D G C : ι → Type) :=
  (i : ι) × (D i × G i × {w : C i × Bool → Rat // ∀ p, w p ∈ Set.Icc (0:Rat) 1})

def request (code : (i : ι) → D i → G i → Tape) (cs : (i : ι) → List (C i))
    (p : Job D G C) :=
  Frame.encode (code p.1 p.2.1 p.2.2.1) (table (arguments p.2.2.2.val) (cs p.1))


/-- The only computational hypothesis on the score family. A single
control must work for all addresses, original arcs and cube vectors. -/
def Evaluates (Z : (i : ι) → Rational.Input (G i) (C i) (I i) (D i) (n i))
    (code : (i : ι) → D i → G i → Tape) (cs : (i : ι) → List (C i)) : Prop :=
  PT (fun p : Job D G C => (request code cs p).length) (request code cs)
    (fun p => ratField ((Z p.1).score p.2.1 p.2.2.1 p.2.2.2.val))

theorem Evaluates.apply {κ : Type} {S : κ → Nat} {y : κ → Tape} (he : Evaluates Z code cs)
    (f : κ → ι) (d : (i : κ) → D (f i)) (e : (i : κ) → G (f i))
    (w : (i : κ) → C (f i) × Bool → Rat)
    (hw : ∀ i p, w i p ∈ Set.Icc (0:Rat) 1)
    (hc : PT S y (fun i => code (f i) (d i) (e i)))
    (ha : PT S y (fun i => table (arguments (w i)) (cs (f i)))) :
    PT S y (fun i => ratField ((Z (f i)).score (d i) (e i) (w i))) := by
  let index := fun i : κ => (⟨f i,d i,e i,w i,hw i⟩ : Job D G C)
  unfold Evaluates at he
  have h := hc.pair ha
  exact h.comp ((he.pull index).relax h.output)

def priceInput {D G I : Type} (code : D → G → Tape) (e : G) (key : I → Tape)
    (query : D → I) (cut : D → Nat) (w : D → Rat) (d : D) : Tape :=
  Frame.encode (code d e) (address key query cut w d)


theorem priceAddress (h : PT R x (fun i => table
    (priceInput (code i) (e i) (key i) (Z i).query (Z i).cut (Z i).w) (ds i))) :
    PT R x (fun i => table (address (key i) (Z i).query (Z i).cut (Z i).w) (ds i)) := by
  unfold priceInput at h
  exact h.tabulate _ h.localInput.left.right

variable [∀ i, Fintype (D i)]

theorem scores (he : Evaluates Z code cs)
    (hd : ∀ i, Order (ds i)) (hc : ∀ i, Order (cs i)) (hq : ∀ i, Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i))) (hj' : ∀ i, j i ≤ n i)
    (hr : PT R x (fun i => ticks (Z i).resolution))
    (hcname : PT R x (fun i => table (ck i) (cs i)))
    (hqname : PT R x (fun i => table (key i) (qs i)))
    (hv : PT R x (fun i => Path.Counter.stateName (cs i) (v i)))
    (hp : PT R x (fun i => coords
      (prepared (key i) (Z i).a (Z i).b (Z i).scale (Z i).lev) (cs i) (qs i)))
    (ht : PT R x (fun i => Words.Generate.output (qs i) (cs i)
      (List.range (n i+1)) (T i)))
    (haddr : PT R x (fun i => table
      (priceInput (code i) (e i) (key i) (Z i).query (Z i).cut (Z i).w) (ds i))) :
    PT R x (fun i => ratField
      (∑ d, (Z i).w d * Rational.estimate (Z i) (T i) (j i) (e i) (v i) d)) := by

  let idx := fun s : StepIndex ds => s.1
  let f := fun i d => (Z i).w d * Rational.estimate (Z i) (T i) (j i) (e i) (v i) d
  have z := haddr.localInput
  have row := z.left
  unfold priceInput address at row
  have cut := z.right.comp (hj.pull idx)
  have args := vectorArguments (Z := fun s => Z (idx s)) (d := record ds)
    (v := fun s => v (idx s)) (T := fun s => T (idx s)) (j := fun s => j (idx s))
    (fun s => hc s.1) (fun s => hq s.1) (fun s => hck s.1) (fun s => hk s.1)
    (fun s => hl s.1) cut (fun s => hj' s.1) (z.right.comp (hr.pull idx))
    (z.right.comp (hcname.pull idx)) (z.right.comp (hqname.pull idx)) row.right.left
    (z.right.comp (hv.pull idx)) (z.right.comp (hp.pull idx)) (z.right.comp (ht.pull idx))
  have score := he.apply idx (record ds) (fun s => e s.1)
    (fun s => Rational.coordinates (Z s.1) (T s.1) (j s.1) (v s.1) (record ds s))
    (fun _ => inCube _ _ _ _ _) row.left args
  have cmp := cut.countNat.same row.right.right.left
  have term := row.right.right.right.mulRat (a := fun s => (Z s.1).w (record ds s))
    (b := fun s => Rational.estimate (Z s.1) (T s.1) (j s.1) (e s.1) (v s.1) (record ds s))
    ((cmp.ite score (PT.const z.input (ratField 0))).eq (by
      intro s
      simp only [idx,beq_iff_eq,Rational.estimate,show ∀ m n, field m = field n ↔ m = n from
        fun m n => ⟨fun h => Codec.nat.injective h,fun h => congrArg field h⟩]
      split <;> rfl))
  exact (haddr.sumMapRat f term).eq (fun i => by rw [Words.Generate.order_sum (hd i)])

end IntervalSums.Machine.Dyadic
