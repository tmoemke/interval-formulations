/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTDyadic
public import IntervalSums.MachineWordsMass
public import IntervalSums.MachineLookupPT
public import IntervalSums.CutConstruct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the query prices from signed coefficients

An address stores the name of its query, its cut, and a binary rational
coefficient. The name comparison uses all its bits. A full table scan
sums the absolute coefficients at the selected query. This gives exactly
the weight used by the rational solver, including empty fibers.
-/

namespace IntervalSums.Machine.Dyadic
open CutGraph CutConstruct Words.Mass

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape}
    {I D G C : ι → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    {ds : (i : ι) → List (D i)} {qs : (i : ι) → List (I i)}
    {key : (i : ι) → I i → Tape}
    {q : (i : ι) → I i}
    {Z : (i : ι) → Rational.Input (G i) (C i) (I i) (D i) (n i)}

def address {I D : Type} (key : I → Tape) (query : D → I)
    (cut : D → Nat) (w : D → Rat) (v : D) : Tape :=
  Frame.encode (key (query v)) (Frame.encode (field (cut v)) (ratField (w v)))

theorem weight (hd : ∀ i, Order (ds i)) (hk : ∀ i, Function.Injective (key i))
    (ha : PT R x (fun i => table
      (address (key i) (Z i).query (Z i).cut (Z i).w) (ds i)))
    (hq : PT R x (fun i => key i (q i))) :
    PT R x (fun i => ratField (Rational.weight (Z i) (q i))) := by
  let f := fun i d => if (Z i).query d = q i then |(Z i).w d| else 0
  let idx := fun j : StepIndex ds => j.1
  have z := ha.localInput
  have r := z.left
  unfold address at r
  have cmp := r.left.same (z.right.comp (hq.pull idx))
  have g := cmp.ite r.right.right.absRat (PT.const z.input (ratField 0))
  apply (ha.sumMapRat f (g.eq ?_)).eq
  · intro i
    classical
    rw [← List.sum_toFinset _ (hd i).nodup, (hd i).univ]
    rfl
  · intro j
    simp only [idx,f,beq_iff_eq,(hk _).eq_iff]
    split <;> rfl


/-- The order on the address and query sets may differ. -/
theorem weights (hd : ∀ i, Order (ds i)) (hk : ∀ i, Function.Injective (key i))
    (ha : PT R x (fun i => table
      (address (key i) (Z i).query (Z i).cut (Z i).w) (ds i)))
    (hq : PT R x (fun i => table (key i) (qs i))) :
    PT R x (fun i => table (fun v => ratField (Rational.weight (Z i) v)) (qs i)) := by
  let idx := fun j : StepIndex qs => j.1
  have z := hq.localInput
  exact hq.tabulate _
    (weight (Z := fun j => Z j.1) (q := record qs) (fun j => hd j.1) (fun j => hk j.1)
      (z.right.comp (ha.pull idx)) z.left)

def slotTable (n : Nat) (g : Nat → Nat) :=
  assoc field (fun j => field (g j)) (List.range (n+1))

variable {g : ι → Nat → Nat} {j : ι → Nat}

theorem slot (hs : PT R x (fun i => slotTable (n i) (g i)))
    (hj : PT R x (fun i => field (j i))) (hv : ∀ i, j i ≤ n i) :
    PT R x (fun i => field (g i (j i))) := by
  unfold slotTable at hs
  exact hs.lookup (v := j) hj (fun _ _ h => Codec.nat.injective h)
    (fun _ => List.nodup_range) (fun i => List.mem_range.mpr (Nat.lt_succ_of_le (hv i)))

theorem slotValues (hs : PT R x (fun i => slotTable (n i) (g i))) :
    PT R x (fun i => table (fun j => field (g i j)) (List.range (n i+1))) := by
  unfold slotTable assoc at hs
  exact hs.tabulate _ hs.localInput.left.right

theorem lastSlot (hs : PT R x (fun i => slotTable (n i) (g i))) :
    PT R x (fun i => field (g i (n i))) := by
  have hn : PT R x (fun i => field (n i)) := by
    have hl := slotValues hs
    exact (hl.size.countNat.subNat (b := fun _ => 1) (PT.const hs.input _)).eq
      (fun i => by simp)
  exact slot hs hn (fun _ => Nat.le_refl _)

end IntervalSums.Machine.Dyadic
