/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInput
public import IntervalSums.RationalStartup
public import IntervalSums.TreeGramTable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting preparation and accesses for the rational coordinate map

One shared sorted table supplies all transformed scale values, units
and levels. A coordinate requires a pass over all queries for the mass
and a pass over both copies of every endpoint, including coincident cuts.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Flow.TreeGram Enumerate

variable {n : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {μ : I → ℝ} (d : Gram.Input P μ) (ε : ℚ) (q : Enumerate.Input I)

def start := Counted.start n (2*ε) (q.data.map d.scale)

theorem start_spec : (start d ε q).1 = d.plan ε q ∧
    (start d ε q).2 ≤ Counted.startup (Fintype.card I) := by
  have h := Counted.start_spec n (2*ε) (q.data.map d.scale)
  rw [show 2*ε/2 = ε by ring,List.length_map,show q.data.length = Fintype.card I from q.read.length] at h
  exact h

theorem transform_spec (x : ℚ) :
    let a := d.plan ε q
    (Counted.transform a x).1 = (a.scale x,a.unit x,a.level x) ∧
      (Counted.transform a x).2 ≤ Counted.access (Fintype.card I) := by
  have h := Counted.transform_spec n (2*ε) (q.data.map d.scale) x
  dsimp only at h
  have hs := (start_spec d ε q).1
  unfold start at hs
  rw [hs,List.length_map,show q.data.length = Fintype.card I from q.read.length] at h
  exact h

def weight (h : ℕ) (i : I) : Work :=
  let v := Counted.transform (d.plan ε q) (d.scale i)
  ⟨if v.1.2.2 = h then d.mass i else 0,v.2+3⟩

def below (h t : ℕ) (j : I × Bool) : Work :=
  let w := weight d ε q h j.1
  ⟨if d.endpoints j < t then |w.val| else 0,w.ops+4⟩

def coordinate (weighted : Bool) (h t : ℕ) : Work :=
  let x := Work.sum (weight d ε q h)
  let y := Work.sum (below d ε q h t)
  ⟨if weighted ∧ 0 < x.val then (t:ℚ) + n/x.val*y.val else t,x.ops + y.ops + 8⟩

theorem coordinate_eq (weighted : Bool) (h t : ℕ) :
    (coordinate d ε q weighted h t).val = d.coords ε q weighted h t := by
  simp only [coordinate,Work.sum_val,below,weight,(transform_spec d ε q _).1,Input.coords,
    Raw.coordinate,Input.level]

def perVisit (i : ℕ) := 1024 * (3*i+1) * Counted.access i

theorem coordinate_ops (weighted : Bool) (h t : ℕ) :
    (coordinate d ε q weighted h t).ops ≤ perVisit (Fintype.card I) := by
  have hh (i : I) : (weight d ε q h i).ops ≤ Counted.access (Fintype.card I) + 3 :=
    Nat.add_le_add_right (transform_spec d ε q _).2 _
  have hx := Work.sum_ops_le hh
  have hy := Work.sum_ops_le (f := below d ε q h t) (fun j => Nat.add_le_add_right (hh j.1) 4)
  rw [Fintype.card_prod,Fintype.card_bool] at hy
  refine (Nat.add_le_add_right (Nat.add_le_add hx hy) 8).trans ?_
  unfold perVisit Counted.access
  nlinarith

end IntervalSums.Signed.Gram.ReaderCost
