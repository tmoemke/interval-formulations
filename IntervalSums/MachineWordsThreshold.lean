/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsAccess

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Threshold tests for decoded candidates

The exponent is bounded by the candidate length. Both the dyadic
stride and all mass data are handled as binary integers. The test
includes the absent case and uses the same truncated subtraction
as the original total decoder.
-/
namespace IntervalSums.Machine.Words.Threshold
open Fields hiding unpack
open SumProgram CutCode Dimensions

variable {ι : Type} {R a b u t total startMass w n j : ι → Nat}
  {x : ι → Tape} {r : ι → Row} {rs : ι → List (List Row)}

def pop : Control Unit where
  enumerate _ := [()]
  complete _ := List.mem_cons_self
  instruction _ h := h.dst.map fun _ => ((),⟨.pop,.stay,.stay,.pop⟩)

theorem pop_run (a b : Nat) :
    Runs ⟨Unit,pop,()⟩ b (ticks a) (ticks b) (ticks (a-b)) [] := by
  refine ⟨b,Nat.le_refl _,(),?_,rfl⟩
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero =>
      have g := ih 0
      rw [Nat.zero_sub] at g
      simp only [ticks,List.replicate_succ,Nat.zero_sub]
      exact g
    | succ a =>
      simp only [ticks,List.replicate_succ,
        Nat.succ_sub_succ_eq_sub]
      exact ih a

theorem tick_sub (ha : PT R x (fun i => ticks (a i))) (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ticks (a i - b i)) :=
  ha.binary hb _ hb.count_bound (fun _ => pop_run _ _)

theorem pow_eq (a : Nat) : field (2^a) = unary (a+1) ++ (ticks a ++ [true]) := by
  have z : value (ticks a) = 0 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [ticks,List.replicate_succ,Binary.value_cons,← ticks,ih]
      rfl
  have h := Binary.field_true (ticks a)
  rw [Binary.value_snoc,z,length_ticks,Bool.toNat_true,Nat.mul_one,Nat.zero_add] at h
  exact h

theorem pow_pt (ha : PT R x (fun i => ticks (a i))) :
    PT R x (fun i => field (2^a i)) := by
  have one : PT R x (fun _ => ticks 1) := PT.const ha.input _
  exact ((tick_add ha one).toUnary.append (ha.append (PT.const ha.input [true]))).eq
    (fun i => (pow_eq _).symm)

theorem at_most (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => [decide (a i ≤ b i)]) := by
  apply ((hb.ltNat ha).ite (PT.const ha.input [false]) (PT.const ha.input [true])).eq
  intro i
  by_cases h : b i < a i
  · simp [h,Nat.not_le_of_lt h]
  · simp [h,Nat.le_of_not_gt h]

theorem test_pt (hr : PT R x (fun i => Frame.encode (ticks (r i).1) (field (r i).2)))
    (hu : PT R x (fun i => field (u i))) (ht : PT R x (fun i => ticks (t i)))
    (hc : PT R x (fun i => field (total i)))
    (hs : PT R x (fun i => field (startMass i))) :
    PT R x (fun i => [test (startMass i) (recover (u i) (t i) (total i) (r i))]) := by
  have one : PT R x (fun _ => field 1) := PT.const hu.input _
  have g := (pow_pt (tick_sub hr.left ht)).mulNat hu
  have cutoff := (((hc.divNat g).addNat one).subNat (hr.right.subNat one)).mulNat g
  apply ((hr.right.ltNat one).ite (PT.const hu.input [false]) (at_most hs cutoff)).eq
  intro i
  by_cases h : (r i).2 = 0
  · simp [h,recover,CutCode.test]
  · simp [h,recover,CutCode.test,show ¬(r i).2 < 1 by omega]

theorem row_pt (ha : PT R x (fun i => Rows.bits (w i) (rs i)))
    (hw : PT R x (fun i => ticks (w i))) (hn : PT R x (fun i => ticks (n i)))
    (hj : PT R x (fun i => ticks (j i))) (ht : PT R x (fun i => ticks (t i)))
    (hu : PT R x (fun i => field (u i)))
    (hc : PT R x (fun i => field (total i)))
    (hs : PT R x (fun i => field (startMass i)))
    (hv : ∀ i, Access.Valid (w i) (n i) (rs i).length (rs i))
    (hj' : ∀ i, j i < (rs i).length) (ht' : ∀ i, t i < n i) :
    PT R x (fun i => [test (startMass i)
      (((rs i)[j i]'(hj' i))[t i]?.bind (recover (u i) (t i) (total i)))]) := by
  let l := fun i => (rs i)[j i]'(hj' i)
  have hl (i) : l i ∈ rs i := List.getElem_mem _
  have h (i) : t i < (l i).length := by rw [(hv i).levels _ (hl i)]; exact ht' i
  let a := fun i => (l i)[t i]'(h i)
  have g := Access.read_pt ha hw hn hj ht (fun i => (hv i).levels) (r := a) (by
    intro i
    rw [List.getElem?_eq_getElem (hj' i),Option.bind_some,List.getElem?_eq_getElem (h i)])
    (fun i => (hv i).symbols _ (hl i) _ (List.getElem_mem _))
  apply (test_pt g hu ht hc hs).eq
  intro i
  rw [List.getElem?_eq_getElem (h i)]
  rfl

end IntervalSums.Machine.Words.Threshold
