/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointRows
public import IntervalSums.MachineOrdCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Projecting the scalar output back to original arc names

Removing the counter states from each letter preserves the selected
path and all its original arc identities, even for parallel arcs.
-/

namespace IntervalSums.Machine.Joint
open Words Catalog
noncomputable section

namespace Aux

variable {V G Y C I D A S J Z : Type} {n : ℕ} [Fintype C] [Fintype I] [Fintype D]
    [DecidableEq I] [DecidableEq C] [Fintype Z] (a : Aux V G S J Z n)
    (p : Signed V G Y C I D A n)

def goal := Guarantee p a.W (fun z => (a.v z:ℝ)) a.η

def receipt (out : Tape) :=
  let L := scalar p a.W
  let c := fun j e => (price p j e:ℝ)
  let v := fun z => (a.v z:ℝ)
  (out = [false] ∧ ∀ x, ¬ L.Accepted x) ∨
    ∃ x, out = true :: table (a.request p).ak (List.ofFn x) ∧ L.Accepted x ∧
      ∀ y, L.Accepted y → L.payoff c v y - a.η * mass v ≤ L.payoff c v x

variable [Nonempty C] [Nonempty I]

theorem forget {out : Tape} (h : a.receipt p out) :
    ∃ L : Option (List (Letter p)),
      out = opt (table (a.request p).ak) L ∧
      a.goal p (opt (table (fun e => p.edge e.1)) L) := by
  rcases h with ⟨hout,hfail⟩ | ⟨x,hout,hx,hbest⟩
  · exact ⟨none,hout, correct p a.W (Or.inl ⟨rfl,hfail⟩)⟩
  · exact ⟨some (List.ofFn x),hout, correct p a.W (Or.inr ⟨x,rfl,hx,hbest⟩)⟩

end Aux

variable {ι : Type} {R n : ι → ℕ} {x y : ι → Tape}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (C i)] [∀ i, Nonempty (I i)] [∀ i, Fintype (Z i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Aux (V i) (G i) (S i) (J i) (Z i) (n i))

theorem project (h : PT R x y) (ho : ∀ i, (a i).receipt (p i) (y i)) :
    ∃ out, PT R x out ∧ ∀ i, (a i).goal (p i) (out i) := by
  choose L hL hv using fun i => (a i).forget (p i) (ho i)
  refine ⟨_,?_,hv⟩
  apply (h.eq hL).byOption
  · intro κ ix he
    exact (PT.const (h.pull ix).input [false]).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix l he hl
    have hu := hl.tabulate (fun j e => (p (ix j)).edge e.1) hl.localInput.left.left
    exact ((PT.const hl.input [true]).append hu).eq (by intro j; rw [Function.comp_apply,he]; rfl)

end
end IntervalSums.Machine.Joint
