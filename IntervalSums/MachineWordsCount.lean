/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsThreshold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a counter on tapes

The loop carries the input, the number of ranks already visited, and the
number of successful threshold tests. It uses only one direction of the
list, skips the ranks of the other direction where necessary, and charges
all intermediate accesses to the binary mass data.
-/
namespace IntervalSums.Machine.Words.Count
open CutCode Dimensions Threshold

theorem next (u t total startMass skip k : Nat) (rs : List (List Row))
    (h : skip+k < rs.length) :
    readCounter u t total startMass skip (k+1) rs =
      readCounter u t total startMass skip k rs +
        if test startMass (rs[skip+k][t]?.bind (recover u t total)) then 1 else 0 := by
  have e : k < (rs.drop skip).length := by rw [List.length_drop]; omega
  rw [readCounter,List.take_succ_eq_append_getElem e,List.countP_append,
    List.countP_singleton,List.getElem_drop]
  rfl

variable {ι : Type} {R u t total startMass w n skip cap : ι → Nat}
  {x : ι → Tape} {rs : ι → List (List Row)}

theorem pt (ha : PT R x (fun i => Rows.bits (w i) (rs i)))
    (hw : PT R x (fun i => ticks (w i))) (hn : PT R x (fun i => ticks (n i)))
    (hj : PT R x (fun i => ticks (skip i))) (ht : PT R x (fun i => ticks (t i)))
    (hk : PT R x (fun i => ticks (cap i)))
    (hu : PT R x (fun i => field (u i)))
    (hc : PT R x (fun i => field (total i)))
    (hs : PT R x (fun i => field (startMass i)))
    (hv : ∀ i, Access.Valid (w i) (n i) (rs i).length (rs i))
    (hj' : ∀ i, skip i + cap i ≤ (rs i).length) (ht' : ∀ i, t i < n i) :
    PT R x (fun i => ticks (readCounter (u i) (t i) (total i) (startMass i)
      (skip i) (cap i) (rs i))) := by
  let f := fun i k => readCounter (u i) (t i) (total i) (startMass i) (skip i) k (rs i)
  let state := fun i k => Frame.encode (x i) (Frame.encode (ticks k) (ticks (f i k)))
  let idx := fun v : (i : ι) × Fin (cap i) => v.1
  have init : PT R x (fun i => state i 0) := by
    apply ((PT.id hk.input).pair ((PT.const hk.input []).pair (PT.const hk.input []))).eq
    intro i
    simp [state,f,readCounter,ticks]
  have step : PT (fun v => R (idx v)) (fun v => state v.1 v.2.val)
      (fun v => state v.1 (v.2.val+1)) := by
    have hk' : Short (fun v => R (idx v)) (fun v => ticks v.2.val) := by
      apply (hk.count_bound.pull idx).mono
      intro v
      rw [length_ticks]
      exact Nat.le_of_lt v.2.isLt
    have hf' : Short (fun v => R (idx v)) (fun v => ticks (f v.1 v.2.val)) := by
      apply hk'.mono
      intro v
      rw [length_ticks,length_ticks]
      exact readCounter_le _ _ _ _ _ _ _
    have z := PT.id (Short.pair (hk.input.pull idx) (hk'.pair hf'))
    have e (v : (i : ι) × Fin (cap i)) : skip v.1 + v.2.val < (rs v.1).length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.2.isLt _) (hj' _)
    have g := row_pt (z.left.comp (ha.pull idx)) (z.left.comp (hw.pull idx))
      (z.left.comp (hn.pull idx)) (tick_add (z.left.comp (hj.pull idx)) z.right.left)
      (z.left.comp (ht.pull idx)) (z.left.comp (hu.pull idx)) (z.left.comp (hc.pull idx))
      (z.left.comp (hs.pull idx)) (fun v => hv _) e (fun v => ht' _)
    have one : PT _ _ (fun _ => ticks 1) := PT.const g.input _
    have hit := g.ite one (PT.const g.input (ticks 0))
    have inc := tick_add z.right.left one
    have sum := z.right.right.append hit
    apply (z.left.pair (inc.pair sum)).eq
    intro v
    simp only [state,f,idx,next _ _ _ _ _ _ _ (e v)]
    split <;> simp [ticks,List.replicate_succ']
  exact (hk.iter state init step).right.right

end IntervalSums.Machine.Words.Count
