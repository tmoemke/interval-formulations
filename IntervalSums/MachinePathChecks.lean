/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathProject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing the exact prefixes on expanded edges

The base edge supplies its ordinary availability bit and increments.
At the dummy transition we check both equality of the endpoint states
and a zero prefix in each coordinate. Subsequent transitions require
one exact binary addition per coordinate.
-/
namespace IntervalSums.Machine.Path.Counter
open Enumerate (Input)
open CutLocal CutGraph
open Words.Lists.Input (frame_inj rows_injective)

variable {C : Type} {N B n : Nat}

def exactPart (cs : List C) (v : State C N B) :=
  table (fun c => field (v c).1.val) cs

def expected (cs : List C) (v : State C N B) (inc : C → Nat) :=
  table (fun c => field ((v c).1.val + inc c)) cs

def increments (cs : List C) (inc : C → Nat) := table (fun c => field (inc c)) cs

theorem equal_fields (cs : Input C) (f g : C → Nat) :
    table (fun c => field (f c)) cs.data = table (fun c => field (g c)) cs.data ↔
      ∀ c, f c = g c := by
  constructor
  · intro h c
    exact field_inj (List.map_inj_left.mp (rows_injective h) c (cs.complete c))
  · intro h
    rw [funext h]

def incAt (inc : Fin n → C → Nat) (j : Fin (n+1)) : C → Nat :=
  Fin.cases (fun _ => 0) inc j

def valid [Fintype C] (j : Fin (n+1)) (u v : State C N B) (inc : Fin n → C → Nat) : Bool :=
  Fin.cases (decide (u = v ∧ ∀ c, (v c).1.val = 0))
    (fun i => decide (∀ c, (v c).1.val = (u c).1.val + inc i c)) j

theorem valid_eq [Fintype C] (cs : Input C) (j : Fin (n+1)) (u v : State C N B)
    (inc : Fin n → C → Nat) :
    valid j u v inc =
      if ticks j.val == [] then
        if stateName cs.data u == stateName cs.data v then
          exactPart cs.data v == increments cs.data (fun _ => 0) else false
      else exactPart cs.data v == expected cs.data u (incAt inc j) := by
  cases j using Fin.cases with
  | zero =>
    simp only [valid,Fin.cases_zero,Fin.val_zero,show (ticks 0 == []) = true from rfl,
      ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff,beq_iff_eq,(state_inj cs).eq_iff,exactPart,increments]
    split <;> simp_all [equal_fields]
  | succ i =>
    have hz : (ticks i.succ.val == []) = false := by simp [ticks]
    rw [valid,Fin.cases_succ,hz,if_neg (by decide : false ≠ true),incAt,Fin.cases_succ]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,beq_iff_eq,exactPart,expected,equal_fields]

section
variable {ι : Type} {R nt U W : ι → Nat} {x : ι → Tape}
    {A : ι → Type} {cs : (i : ι) → Input (A i)}
    {key : (i : ι) → A i → Tape}
    {u v : (i : ι) → State (A i) (U i) (W i)}
    {f : (i : ι) → A i → Nat}

theorem exact_pt (hu : PT R x (fun i => stateName (cs i).data (u i))) :
    PT R x (fun i => exactPart (cs i).data (u i)) := by
  unfold stateName at hu
  exact hu.tabulate _ hu.localInput.left.left

theorem expected_pt (hk : ∀ i, Function.Injective (key i))
    (hc : PT R x (fun i => table (key i) (cs i).data))
    (hu : PT R x (fun i => stateName (cs i).data (u i)))
    (hf : PT R x (fun i => increments (cs i).data (f i))) :
    PT R x (fun i => expected (cs i).data (u i) (f i)) := by
  let idx := fun j : StepIndex (fun i => (cs i).data) => j.1
  have z := hc.localInput
  have keys := z.right.comp (hc.pull idx)
  have old := z.right.comp ((exact_pt hu).pull idx)
  have delta := z.right.comp (hf.pull idx)
  unfold increments at delta
  unfold exactPart at old
  have a := old.indirect keys z.left (fun j => hk (idx j)) (fun j => (cs _).complete _)
  have b := delta.indirect keys z.left (fun j => hk (idx j)) (fun j => (cs _).complete _)
  exact hc.tabulate _ (a.addNat b)

variable [∀ i, Fintype (A i)] {j : (i : ι) → Fin (nt i+1)}
    {inc : (i : ι) → Fin (nt i) → A i → Nat}

theorem valid_pt (hk : ∀ i, Function.Injective (key i))
    (hc : PT R x (fun i => table (key i) (cs i).data))
    (hu : PT R x (fun i => stateName (cs i).data (u i)))
    (hv : PT R x (fun i => stateName (cs i).data (v i)))
    (hj : PT R x (fun i => ticks (j i).val))
    (hf : PT R x (fun i => increments (cs i).data (incAt (inc i) (j i)))) :
    PT R x (fun i => [valid (j i) (u i) (v i) (inc i)]) := by
  have zero := hj.same (PT.const hj.input [])
  have hz : PT R x (fun i => increments (cs i).data (fun _ => 0)) :=
    hc.tabulate _ (PT.const hc.localInput.input (field 0))
  have before := (hu.same hv).ite ((exact_pt hv).same hz) (PT.const hj.input [false])
  have after := (exact_pt hv).same (expected_pt hk hc hu hf)
  apply (zero.ite before after).eq
  intro i
  rw [valid_eq (cs i)]
  split
  · split <;> rfl
  · rfl

end
end IntervalSums.Machine.Path.Counter
