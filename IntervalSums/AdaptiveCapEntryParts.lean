/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Computing the ordered parts of a first-open command -/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine Adaptive Adaptive.Cap
noncomputable section

def plan (C : Case) (t : Act C.X C.B) :=
  Frame.encode (cmd t).code (Frame.encode (field (C.P.u (cmd t).pivot))
    (Frame.encode (C.state (src t)) (table (Listing.part C.state C.key) (parts t))))

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}
    {p : (i : ι) → Pivot (D i).X (D i).B} {K : (i : ι) → Block (D i).n}
    {e : (i : ι) → Letter (D i).G (D i).n (D i).B}
    {k : (i : ι) → Fin (p i).offers.length} {y : ι → Bool}

theorem branch_pt (g : PT R x (fun i => block (K i))) :
    PT R x (fun i => table (Listing.part (D i).state (D i).key) (branch (K i))) := by
  have z := PT.const g.input []
  have ok := (PT.const g.input (field 0)).ltNat (lenBlock_pt g)
  apply (ok.ite (((PT.const g.input [false]).pair (begin_pt g)).pair z) z).eq
  intro i
  simp only [branch,decide_eq_true_eq]
  split <;> rfl

theorem start_plan (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => (D i).pivot (p i)))
    (a : PT R x (fun i => (D i).data.letter (D i).key (e i))) :
    PT R x (fun i => (D i).plan (.inl (p i,e i))) := by
  have z := PT.const h.input []
  have t := PT.const h.input [true]
  have f := PT.const h.input [false]
  have c := t.pair (f.pair (g.right.right.left.pair (PT.const h.input
    (Frame.encode (Cell.code ⟨0,0⟩) (field 0)))))
  have u := atScan_pt (k := fun i => Fin.last (p i).offers.length) g (offers_pt h g).size.countNat
  have b := (f.pair u).pair z
  have os := (initial_pt h g.left).ite ((t.pair a.left).pair b) b
  apply (c.pair ((capacity_pt h g).pair ((begin_pt g.left).pair os))).eq
  intro i
  simp only [plan,parts,decide_eq_true_eq]
  split <;> rfl

theorem scan_plan (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => (D i).pivot (p i)))
    (hk : PT R x (fun i => field (k i).val)) (hy : PT R x (fun i => [y i]))
    (a : PT R x (fun i => (D i).data.ask ((p i).offers.get (k i)))) :
    PT R x (fun i => (D i).plan (.inr (.inl ⟨p i,k i,y i⟩))) := by
  have z := PT.const h.input []
  have f := PT.const h.input [false]
  have one := PT.const h.input (field 1)
  have amount := hy.ite one (PT.const h.input (field 0))
  have b := (a.right.left.addNat one).append a.right.right.left
  have c := f.pair (f.pair (g.right.right.left.pair (b.pair amount)))
  have u := atScan_pt (k := fun i => (k i).succ) g (hk.addNat one)
  have v := atScan_pt (k := fun i => (k i).castSucc) g hk
  apply (c.pair ((capacity_pt h g).pair (u.pair ((f.pair v).pair z)))).eq
  intro i
  have ey : (if y i then field 1 else field 0) = field (y i).toNat := by cases y i <;> rfl
  rw [ey]
  rfl

theorem finish_plan (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => (D i).plan (.inr (.inr (p i)))) := by
  have t := PT.const h.input [true]
  have f := PT.const h.input [false]
  have c := f.pair (t.pair (g.right.right.left.pair (PT.const h.input
    (Frame.encode (Cell.code ⟨0,0⟩) (field 0)))))
  have u := atScan_pt (k := fun _ => 0) g (PT.const h.input (field 0))
  have j := g.right.right.left
  have left := branch_pt (D := D) (K := fun i => (p i).before)
    (g.left.left.pair ((j.subNat (PT.const h.input (field 1))).pair t))
  have lit := g.right.right.right.right.left
  have after : PT R x (fun i => [!(p i).lit]) :=
    (lit.ite f t).eq (by intro i; simp [Pivot.lit]; split <;> simp_all)
  have right := branch_pt (D := D) (K := fun i => (p i).after)
    (j.pair (g.left.right.left.pair after))
  have body := (left.append ((t.pair g.right.left).pair (PT.const h.input []))).append right
  apply (c.pair ((capacity_pt h g).pair (u.pair body))).eq
  intro i
  simp only [plan,parts,table_append]
  rfl
end
end IntervalSums.MixedPivot.Case
