/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPCatalog
public import IntervalSums.MachineOrdExtra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing turn annotations on tape

Check the suffix update modulo the number of memories, including the
one-element memory alphabet. The order of the two unary tests follows
the geometric side of the gap.
-/
namespace IntervalSums.Machine.LPPT
open Catalog Ordinary

variable {ι : Type} {R n H D k : ι → ℕ} {x : ι → Tape}
    {A S : ι → Type} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {a b c : (i : ι) → Option (Fin (2^k i))}

theorem empty (ha : PT R x (fun i => opt fin (a i))) :
    TestsPT R x (fun i => a i = none) :=
  (ha.same (PT.const ha.input [false])).eq (fun i => by
    dsimp only
    cases a i <;> simp [opt])

theorem present (ha : PT R x (fun i => opt fin (a i))) :
    TestsPT R x (fun i => a i ≠ none) :=
  ((empty ha).ite (PT.const ha.input [false]) (PT.const ha.input [true])).eq
    (fun i => by by_cases h : a i = none <;> simp [h])

theorem label (ha : PT R x (fun i => opt fin (a i))) :
    TestsPT R x (fun i => ∃ v, a i = some v ∧ (TurnRead.rules (k i)).root v) := by
  apply ha.byOption
  · intro κ ix eq
    exact PT.falseBit (ha.input.pull ix) (fun v => by simp [eq])
  · intro κ ix v eq hv
    apply (hv.countNat.decNatEq (m := fun _ => 0) (PT.const hv.input _)).truth.iffBit
    intro j
    simp only [eq]
    apply Iff.trans _ (OrdPT.existsSome _ _)
    change (v j).val = 0 ↔ v j = Turns.memory _ 0
    rw [Fin.ext_iff]
    simp only [Turns.memory,Nat.zero_mod]

theorem descend (dir : Bool) {u : (i : ι) → Fin (2^k i)}
    (hk : PT R x (fun i => ticks (k i)))
    (hu : PT R x (fun i => fin (u i))) (ha : PT R x (fun i => opt fin (a i))) :
    TestsPT R x (fun i => ∀ v, a i = some v → v = Turns.descend (u i) dir) := by
  apply ha.byOption
  · intro κ ix eq
    exact PT.trueBit (ha.input.pull ix) (fun v => by simp [eq])
  · intro κ ix v eq hv
    have two : PT R x (fun _ => field 2) := PT.const hk.input _
    have bit : PT R x (fun _ => field dir.toNat) := PT.const hk.input _
    have val := ((two.mulNat hu.countNat).addNat bit).modNat hk.powTwo
    apply (hv.countNat.decNatEq (val.pull ix)).truth.iffBit
    intro j
    simp [eq]
    rw [Fin.ext_iff]; rfl

theorem testNode (s : (i : ι) → State (n i) (H i) (D i) (S i)) (j : ι → ℕ)
    (hk : PT R x (fun i => ticks (k i))) (ha : PT R x (fun i => opt fin (a i)))
    (hb : PT R x (fun i => opt fin (b i))) (hc : PT R x (fun i => opt fin (c i))) :
    TestsPT R x (fun i => OrdPT.testNode (TurnRead.rules (k i)) (s i) (j i) (a i) (b i) (c i)) := by
  apply ha.byOption
  · intro κ ix eq
    exact PT.falseBit (ha.input.pull ix) (fun v => by simp [eq,OrdPT.testNode])
  · intro κ ix v eq hv
    exact ((descend false (hk.pull ix) hv (hb.pull ix)).andBit
      (descend true (hk.pull ix) hv (hc.pull ix))).iffBit
      (fun i => by simp [eq,OrdPT.testNode,TurnRead.rules])

variable {d : (i : ι) → Move (n i) (A i)}
    {v : (i : ι) → Flow.Branch (State (n i) (H i) (D i) (S i))}
    {e : (i : ι) → S i → Tape}

theorem allowed (s : (i : ι) → State (n i) (H i) (D i) (S i))
    (hk : PT R x (fun i => ticks (k i)))
    (hd : PT R x (fun i => action (f i) (d i)))
    (hv : PT R x (fun i => branch (state (e i)) (v i)))
    (ha : PT R x (fun i => opt fin (a i))) (hb : PT R x (fun i => opt fin (b i)))
    (hc : PT R x (fun i => opt fin (c i))) :
    TestsPT R x (fun i => OrdPT.allowed (TurnRead.rules (k i)) (s i) (a i) (b i) (c i) (d i) (v i)) := by
  have terminal := (PT.trueBit hk.input (p := fun i => (TurnRead.rules (k i)).entry (s i) (a i))
    (fun i => by cases a i <;> exact trivial)).andBit ((empty hb).andBit (empty hc))
  have left := (testNode s (fun i => (s i).hi.val+1) hk ha hb hc).andBit
    ((present hb).andBit (empty hc))
  have right := (testNode s (fun i => (s i).lo.val) hk ha hc hb).andBit
    ((present hb).andBit (empty hc))
  apply hd.byMove
  · intro κ ix ed
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact (terminal.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
  · intro κ ix ed
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact (left.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
  · intro κ ix ed
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact (right.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
  · intro κ ix j a' ed hj ha'
    have g := (testNode (fun i => s (ix i)) (fun i => (j i).val+1)
      (hk.pull ix) (ha.pull ix) (hb.pull ix) (hc.pull ix)).andBit
      (((present hb).pull ix).andBit ((present hc).pull ix))
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact (terminal.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact (g.pull k).iffBit
        (fun i => by simp only [ed,ev,OrdPT.allowed])

theorem extra {t : (i : ι) → Enumerate.Turn.Candidate (n i) (H i) (D i) (k i) (S i) (A i)}
    (hk : PT R x (fun i => ticks (k i)))
    (ht : PT R x (fun i => candidate (e i) (f i) (t i))) :
    TestsPT R x (fun i => Decorated.Extra (TurnRead.rules (k i))
      (t i).1.1 (t i).1.2.1 (t i).1.2.2 (t i).2.1 (t i).2.2.1 (t i).2.2.2) := by
  unfold candidate Catalog.base pairKey at ht
  exact (allowed (fun i => (t i).1.1) hk ht.left.right.left ht.left.right.right
    ht.right.left ht.right.right.left ht.right.right.right).iffBit
      (fun i => OrdPT.allowed_iff ..)

end IntervalSums.Machine.LPPT
