/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsCount
public import IntervalSums.MachineRatPTSum
public import IntervalSums.CutTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing cumulative masses and cut values

Mass data have one row per query. Each row gives its positive or zero
integer weight, its level, and the start in the chosen reading direction.
The total uses an exact binary sum. Neither its magnitude nor a spacing
parameter is used as a loop count.
-/
namespace IntervalSums.Machine.Words.Mass
open CutCode CutTables Threshold Dimensions

structure Order {A : Type} (l : List A) : Prop where
  nodup : l.Nodup
  complete : ∀ a, a ∈ l

namespace Order

variable {A : Type} [Fintype A] {l : List A}

theorem univ [DecidableEq A] (hl : Order l) : l.toFinset = Finset.univ := by
  ext a
  simp [hl.complete]

theorem length (hl : Order l) : l.length = Fintype.card A := by
  classical
  rw [← List.toFinset_card_of_nodup hl.nodup,hl.univ,Finset.card_univ]

theorem sum (hl : Order l) (f : A → ℕ) :
    (l.map (fun v => (f v : ℚ))).sum = ((∑ v, f v : ℕ) : ℚ) := by
  classical
  rw [← List.sum_toFinset _ hl.nodup,hl.univ,Nat.cast_sum]

end Order

def entry {A : Type} (w lev start : A → ℕ) (v : A) :=
  Frame.encode (field (w v)) (Frame.encode (ticks (lev v)) (field (start v)))

variable {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)]
  {R h k t j skip : ι → Nat} {x : ι → Tape} {l : (i : ι) → List (I i)}
  {w lev start : (i : ι) → I i → Nat} {cap : ι → Nat → Nat}
  {rs : ι → List (List Row)} {q : (i : ι) → I i}

theorem total_pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (entry (w i) (lev i) (start i)) (l i)))
    (hk : PT R x (fun i => field (k i))) (hh : PT R x (fun i => ticks (h i)))
    (ht : PT R x (fun i => ticks (t i))) (hj : PT R x (fun i => field (j i))) :
    PT R x (fun i => field (CutMass.total (w i) (lev i) (start i) (k i) (h i) (t i) (j i))) := by
  let f := fun i v => if start i v ≤ j i then
      k i * w i v * 2 ^ (h i - ((t i - lev i v) + (lev i v - t i))) else 0
  let idx := fun s : StepIndex l => s.1
  have z := ha.localInput
  have e := z.left
  unfold entry at e
  have h₁ := z.right.comp (ht.pull idx)
  have h₂ := e.right.left
  have exp := tick_sub (z.right.comp (hh.pull idx))
    (tick_add (tick_sub h₁ h₂) (tick_sub h₂ h₁))
  have g := ((z.right.comp (hk.pull idx)).mulNat e.left).mulNat (pow_pt exp)
  have yes := at_most e.right.right (z.right.comp (hj.pull idx))
  have u := yes.ite g (PT.const g.input (field 0))
  have recs := u.eq (z := fun v : StepIndex l => field (f v.1 (record l v))) (by
    intro v
    unfold f
    simp only [idx,decide_eq_true_eq]
    split <;> rfl)
  have s := ha.sumMapRat (fun i v => (f i v : ℚ)) recs.natRat
  apply s.numerator.eq
  intro i
  rw [(hl i).sum (f i),Rat.num_natCast,Int.natAbs_natCast]
  rfl

theorem decode_pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (entry (w i) (lev i) (start i)) (l i)))
    (hk : PT R x (fun i => field (k i))) (hh : PT R x (fun i => ticks (h i)))
    (ht : PT R x (fun i => ticks (lev i (q i))))
    (hj : PT R x (fun i => field (j i)))
    (hs : PT R x (fun i => field (start i (q i))))
    (hp : PT R x (fun i => ticks (skip i)))
    (hc : PT R x (fun i => ticks (cap i (lev i (q i)))))
    (hr : PT R x (fun i => Rows.bits (widthOf (k i)) (rs i)))
    (hv : ∀ i, Access.Valid (widthOf (k i)) (h i+1) (rs i).length (rs i))
    (hcap : ∀ i, skip i + cap i (lev i (q i)) ≤ (rs i).length)
    (ht' : ∀ i, lev i (q i) ≤ h i) :
    PT R x (fun i => ticks (decode (h i) (k i) (w i) (lev i) (start i) (cap i)
      (j i) (skip i) (rs i) (q i))) := by
  have one : PT R x (fun _ => ticks 1) := PT.const hk.input _
  have g := Count.pt hr (width_ticks hk) (tick_add hh one) hp ht hc (pow_pt hh)
    (total_pt hl ha hk hh ht hj) (total_pt hl ha hk hh ht hs)
    hv hcap (fun i => Nat.lt_succ_of_le (ht' i))
  apply ((at_most hs hj).ite g (PT.const hk.input (ticks 0))).eq
  intro i
  simp only [decode,decide_eq_true_eq]
  split <;> rfl

end IntervalSums.Machine.Words.Mass
