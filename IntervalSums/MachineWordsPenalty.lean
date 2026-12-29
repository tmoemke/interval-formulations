/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsTests
public import IntervalSums.MachineDyadicQuery
public import IntervalSums.MachinePathNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the penalty on an expanded transition

At each query we sum the number of failed tests over all coordinates.
The address table gives the rational weight of this query. The machine
multiplies the two and sums over the queries. The cut zero uses cut zero
also for the preceding lookup, as in the original recurrence.
-/
namespace IntervalSums.Machine.Words.Penalty
open CutGraph CutLocal Mass Dyadic

def term {G I D C : Type} {n N B : ℕ} (Z : Rational.Input G C I D n)
    (T : CutPaths.Tables C I) (j : ℕ) (u v : CutLocal.State C N B) (q : I) (c : C) :=
  localTests (Z.a q) (Z.b q) (2^min (Z.lev c q) Z.resolution) j
    ((u c).1.val / 2^(Z.lev c q-Z.resolution)) ((v c).1.val / 2^(Z.lev c q-Z.resolution))
    ((CutLocal.entry T (j-1) u c).1 q) ((CutLocal.entry T (j-1) u c).2 q)
    ((CutLocal.entry T j v c).1 q) ((CutLocal.entry T j v c).2 q)

variable {ι : Type} {R n N B j : ι → ℕ} {x : ι → Tape}
    {I C D G : ι → Type} {Z : (i : ι) → Rational.Input (G i) (C i) (I i) (D i) (n i)}
    {T : (i : ι) → CutPaths.Tables (C i) (I i)}
    {u v : (i : ι) → CutLocal.State (C i) (N i) (B i)}
    {q : (i : ι) → I i} {c : (i : ι) → C i}
    {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)} {ds : (i : ι) → List (D i)}
    {ck : (i : ι) → C i → Tape} {key : (i : ι) → I i → Tape}

theorem coord_pt
    (hc : ∀ i, Order (cs i)) (hq : ∀ i, Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i))) (hj' : ∀ i, j i ≤ n i)
    (hr : PT R x (fun i => ticks (Z i).resolution))
    (hcname : PT R x (fun i => table (ck i) (cs i)))
    (hqname : PT R x (fun i => table (key i) (qs i)))
    (hu : PT R x (fun i => Path.Counter.stateName (cs i) (u i)))
    (hv : PT R x (fun i => Path.Counter.stateName (cs i) (v i)))
    (hp : PT R x (fun i => coords
      (prepared (key i) (Z i).a (Z i).b (Z i).scale (Z i).lev) (cs i) (qs i)))
    (ht : PT R x (fun i => Generate.output (qs i) (cs i) (List.range (n i+1)) (T i)))
    (hx : PT R x (fun i => key i (q i))) (hy : PT R x (fun i => ck i (c i))) :
    PT R x (fun i => field (term (Z i) (T i) (j i) (u i) (v i) (q i) (c i))) := by
  unfold Path.Counter.stateName at hu hv
  have p := hu.indirect hcname hy hck (fun i => (hc i).complete _)
  have s := hv.indirect hcname hy hck (fun i => (hc i).complete _)
  unfold coords at hp
  have coord := hp.indirect hcname hy hck (fun i => (hc i).complete _)
  have qdata := coord.indirect hqname hx hk (fun i => (hq i).complete _)
  unfold prepared at qdata
  have before := Threshold.tick_sub hj (b := fun _ => 1) (PT.const hj.input _)
  have prev := Lookup.entry (v := u) ht hcname hy hck (fun i => (hc i).complete _) before
    (fun i => Nat.le_trans (Nat.sub_le _ _) (hj' i)) p.right (fun i => hl i _ _)
    hqname hx hk (fun i => (hq i).complete _)
  have now := Lookup.entry (v := v) ht hcname hy hck (fun i => (hc i).complete _) hj
    hj' s.right (fun i => hl i _ _) hqname hx hk (fun i => (hq i).complete _)
  unfold Tables.row at prev now
  exact Tests.dyadic_pt qdata.right.left qdata.right.right.left qdata.right.right.right.right
    hr hj.countNat p.left s.left prev now

variable [∀ i, Fintype (C i)]

theorem query_pt
    (hc : ∀ i, Order (cs i)) (hq : ∀ i, Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i))) (hj' : ∀ i, j i ≤ n i)
    (hr : PT R x (fun i => ticks (Z i).resolution))
    (hcname : PT R x (fun i => table (ck i) (cs i)))
    (hqname : PT R x (fun i => table (key i) (qs i)))
    (hu : PT R x (fun i => Path.Counter.stateName (cs i) (u i)))
    (hv : PT R x (fun i => Path.Counter.stateName (cs i) (v i)))
    (hp : PT R x (fun i => coords
      (prepared (key i) (Z i).a (Z i).b (Z i).scale (Z i).lev) (cs i) (qs i)))
    (ht : PT R x (fun i => Generate.output (qs i) (cs i) (List.range (n i+1)) (T i)))
    (hx : PT R x (fun i => key i (q i))) :
    PT R x (fun i => ratField (Rational.tests (Z i) (T i) (j i) (u i) (v i) (q i))) := by
  let idx := fun s : StepIndex cs => s.1
  let f := fun i c => term (Z i) (T i) (j i) (u i) (v i) (q i) c
  have z := hcname.localInput
  have g := coord_pt (Z := fun s => Z (idx s)) (c := record cs) (q := fun s => q (idx s))
    (fun s => hc (idx s)) (fun s => hq (idx s)) (fun s => hck (idx s)) (fun s => hk (idx s))
    (fun s => hl (idx s)) (z.right.comp (hj.pull idx)) (fun s => hj' (idx s))
    (z.right.comp (hr.pull idx)) (z.right.comp (hcname.pull idx)) (z.right.comp (hqname.pull idx))
    (z.right.comp (hu.pull idx)) (z.right.comp (hv.pull idx))
    (z.right.comp (hp.pull idx)) (z.right.comp (ht.pull idx)) (z.right.comp (hx.pull idx)) z.left
  exact (hcname.sumMapRat (fun i c => (f i c : ℚ)) g.natRat).eq (fun i => by
    rw [(hc i).sum (f i)]
    rfl)

variable [∀ i, Fintype (I i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]

theorem sum_pt
    (hc : ∀ i, Order (cs i)) (hq : ∀ i, Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i))) (hj' : ∀ i, j i ≤ n i)
    (hr : PT R x (fun i => ticks (Z i).resolution))
    (hcname : PT R x (fun i => table (ck i) (cs i)))
    (hqname : PT R x (fun i => table (key i) (qs i)))
    (hu : PT R x (fun i => Path.Counter.stateName (cs i) (u i)))
    (hv : PT R x (fun i => Path.Counter.stateName (cs i) (v i)))
    (hp : PT R x (fun i => coords
      (prepared (key i) (Z i).a (Z i).b (Z i).scale (Z i).lev) (cs i) (qs i)))
    (ht : PT R x (fun i => Generate.output (qs i) (cs i) (List.range (n i+1)) (T i)))
    (hd : ∀ i, Order (ds i))
    (haddr : PT R x (fun i => table
      (address (key i) (Z i).query (Z i).cut (Z i).w) (ds i))) :
    PT R x (fun i => ratField (∑ q, Rational.weight (Z i) q *
      Rational.tests (Z i) (T i) (j i) (u i) (v i) q)) := by
  let idx := fun s : StepIndex qs => s.1
  let f := fun i q => Rational.weight (Z i) q *
    Rational.tests (Z i) (T i) (j i) (u i) (v i) q
  have z := hqname.localInput
  have g := query_pt (Z := fun s => Z (idx s)) (q := record qs)
    (fun s => hc (idx s)) (fun s => hq (idx s)) (fun s => hck (idx s)) (fun s => hk (idx s))
    (fun s => hl (idx s)) (z.right.comp (hj.pull idx)) (fun s => hj' (idx s))
    (z.right.comp (hr.pull idx)) (z.right.comp (hcname.pull idx)) (z.right.comp (hqname.pull idx))
    (z.right.comp (hu.pull idx)) (z.right.comp (hv.pull idx))
    (z.right.comp (hp.pull idx)) (z.right.comp (ht.pull idx)) z.left
  have w := Dyadic.weight (Z := fun s => Z (idx s)) (q := record qs)
    (fun s => hd (idx s)) (fun s => hk (idx s)) (z.right.comp (haddr.pull idx)) z.left
  exact (hqname.sumMapRat f (w.mulRat g)).eq (fun i => by
    rw [Generate.order_sum (hq i) (f i)])

end IntervalSums.Machine.Words.Penalty
