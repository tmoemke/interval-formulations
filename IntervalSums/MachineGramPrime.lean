/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleAll
public import IntervalSums.GramReaderCostProbe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The bounded search for the comparison modulus on tape -/
namespace IntervalSums.Machine.GramLP
open Comparison Signed.Gram.ReaderCost Words.Dimensions
open scoped Classical
variable {ι : Type} {R n U : ι → ℕ} {x : ι → Machine.Tape}

theorem prime_test (h : PT R x (fun i => ticks (n i))) :
    TestsPT R x (fun i => Nat.Prime (n i)) := by
  have two := PT.truth ((PT.const h.input (field 2)).decNatLe h.countNat)
  have every := h.everyRange (fun i k => k ∣ n i → k = 1) (by
    intro κ ix j y _ z g
    have d := (z.comp (h.countNat.pull ix)).modNat g.countNat
    have dvd := (d.decNatEq (m := fun _ => 0) (PT.const g.input _)).truth.iffBit
      (fun _ => Nat.dvd_iff_mod_eq_zero.symm)
    exact dvd.impBit (g.countNat.decNatEq (m := fun _ => 1) (PT.const g.input _)).truth)
  exact (two.andBit every).iffBit (fun i => (Nat.prime_def_lt).symm)

noncomputable def eligible (U n : ℕ) :=
  ScalePT.bit (4096 * U < n ∧ Nat.Prime n)

theorem first_eligible {u : ℕ} (h : 0 < u) :
    ((List.range (8192*u+1)).filter (eligible u))[0]? = some (prime u h) := by
  let p := prime u h
  have hp := prime_spec h
  have yes : eligible u p = true := (ScalePT.bit_true _).mpr ⟨hp.2.1,hp.1⟩
  have no : (List.range p).filter (eligible u) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha he
    have lt := List.mem_range.mp ha
    obtain ⟨hs,ht⟩ := (ScalePT.bit_true _).mp he
    exact (Nat.not_le_of_lt lt) (Nat.find_min' (prime_exists h)
      ⟨ht,hs,lt.le.trans hp.2.2⟩)
  have le : p ≤ 8192*u := hp.2.2
  rw [show 8192*u+1 = (p+1)+(8192*u-p) by omega,List.range_add,List.filter_append,
    List.range_succ,List.filter_append,no,List.nil_append]
  simp only [List.filter_cons,yes,ite_true,List.filter_nil,List.singleton_append]
  rfl

theorem prime_pt (hu : ∀ i, 0 < U i) (h : PT R x (fun i => ticks (U i))) :
    PT R x (fun i => ticks (prime (U i) (hu i))) := by
  have s := tick_mul (a := fun _ => 8192) (PT.const h.input _) h
  have l := Words.Lists.range_pt (tick_add s (b := fun _ => 1) (PT.const h.input _))
  have z := l.localInput
  have t := (PT.const h.input (field 4096)).mulNat h.countNat
  let ix := fun j : StepIndex (fun i => List.range (8192*U i+1)) => j.1
  have good := (z.right.comp (t.pull ix)).ltNat z.left.countNat
  have f := l.filterTable (fun i => eligible (U i)) (good.truth.andBit (prime_test z.left))
  exact f.nth (j := fun _ => 0) (PT.const h.input []) (fun i => first_eligible (hu i))

end IntervalSums.Machine.GramLP
