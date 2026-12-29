/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Charging the pivot letter and reading the reward of one offer -/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord
noncomputable section

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}
    {p : (i : ι) → Pivot (D i).X (D i).B} {K : (i : ι) → Block (D i).n}
    {e : (i : ι) → Letter (D i).G (D i).n (D i).B}
    {k : (i : ι) → Fin (p i).offers.length} {y : ι → Bool}

theorem arc_pt (g : PT R x (fun i => (D i).data.letter (D i).key (e i))) :
    PT R x (fun i => table (D i).name (ServiceDP.arc (D i).X (e i))) := by
  let f := PT.const g.input [false]
  let t := PT.const g.input [true]
  let n := PT.const g.input []
  have a := g.right
  have b := f.pair (f.pair (a.left.pair a.right.left))
  have l := a.right.right.left.ite ((f.pair (t.pair a.left)).pair n) n
  apply (b.pair l).eq
  intro i
  simp only [ServiceDP.arc,table_cons,name]
  split <;> rfl

theorem report_pt {j : (i : ι) → (D i).I}
    (g : PT R x (fun i => (D i).data.letter (D i).key (e i)))
    (a : PT R x (fun i => (D i).data.ask (j i))) :
    PT R x (fun i => ratField ((D i).data.report (j i) (e i))) :=
  PT.lookup (v := j) (key := fun i => (D i).data.name)
    (val := fun i u => ratField ((D i).data.report u (e i)))
    (l := fun i => (D i).data.requests.data) g.right.right.right.right.right a.left
    (fun i _ h => (D i).data.ni h) (fun i => (D i).data.requests.nodup)
    (fun i => (D i).data.requests.complete _)

theorem base_height (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => block (K i))) :
    PT R x (fun i => field (len (K i) * (Fintype.card (D i).I + 2))) :=
  (lenBlock_pt g).mulNat ((count_pt h).addNat (PT.const h.input (field 2)))

theorem start_payload (solve : Bool) (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => (D i).pivot (p i)))
    (a : PT R x (fun i => (D i).data.letter (D i).key (e i))) :
    PT R x (fun i => (D i).payload solve (.inl (p i,e i))) := by
  have z := PT.const h.input []
  have test := initial_pt h g.left
  have due := test.ite a.right.right.right.right.left (PT.const h.input (ratField 0))
  have keys := test.ite (arc_pt a) z
  have ht := (base_height h g.left).addNat ((count_pt h).addNat (PT.const h.input (field 1)))
  cases solve with
  | false =>
    apply (due.pair (z.pair keys)).eq
    intro i
    by_cases b : (p i).block = initial (D i).n <;>
      simp [payload,Case.due,donation,ServiceDP.outputs,ServiceDP.marks,ServiceDP.served,parts,b]
  | true =>
    have cost : PT R x (fun i => ratField ((D i).due (.inl (p i,e i)))) :=
      due.eq (by intro i; simp only [Case.due,decide_eq_true_eq]; split <;> rfl)
    apply (ht.pair (cost.negRat.pair keys)).eq
    intro i
    by_cases b : (p i).block = initial (D i).n <;>
      simp [payload,penalty,donation,ServiceDP.outputs,ServiceDP.marks,ServiceDP.served,
        parts,b,height,src,beginAt]

theorem finish_payload (solve : Bool) (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => (D i).payload solve (.inr (.inr (p i)))) := by
  have z := PT.const h.input []
  have due := g.right.right.right.right.right.left
  have keys := arc_pt g.right
  have ht := base_height h g.left
  have m (i : ι) : ServiceDP.outputs (.inr (.inr (p i))) =
      ServiceDP.arc (D i).X (p i).edge := by
    simp only [ServiceDP.outputs,ServiceDP.marks,ServiceDP.served,parts,branch]
    split <;> split <;> simp
  cases solve with
  | false =>
    apply (due.pair (z.pair keys)).eq
    intro i; simp [payload,Case.due,donation,m]
  | true =>
    apply (ht.pair (due.negRat.pair keys)).eq
    intro i
    simp [payload,penalty,donation,Case.due,m,height,src,atScan]

theorem scan_payload (solve : Bool) (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => (D i).pivot (p i)))
    (hk : PT R x (fun i => field (k i).val)) (hy : PT R x (fun i => [y i]))
    (a : PT R x (fun i => (D i).data.ask ((p i).offers.get (k i)))) :
    PT R x (fun i => (D i).payload solve (.inr (.inl ⟨p i,k i,y i⟩))) := by
  have z := PT.const h.input []
  have f := PT.const h.input (ratField 0)
  have r := report_pt g.right a
  have keys := hy.ite (((PT.const h.input [true]).pair a.left).pair z) z
  cases solve with
  | false =>
    have info := hy.ite ((a.left.pair r).pair z) z
    apply (f.pair (info.pair keys)).eq
    intro i; cases y i <;>
      simp [payload,Case.due,donation,ServiceDP.outputs,ServiceDP.marks,ServiceDP.served,
        parts,pair,name]
  | true =>
    have ht := (base_height h g.left).addNat (hk.addNat (PT.const h.input (field 1)))
    have cost := hy.ite (a.right.right.right.mulRat r) f
    apply (ht.pair (cost.pair keys)).eq
    intro i; cases y i <;>
      simp [payload,penalty,Case.due,donation,ServiceDP.outputs,ServiceDP.marks,
        ServiceDP.served,parts,name,src,height,atScan]

end
end IntervalSums.MixedPivot.Case
