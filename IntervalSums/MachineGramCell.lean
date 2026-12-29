/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDotGram
public import IntervalSums.MachineTriple

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a Gram cell from its factors

The input contains the transition coefficient and the two child values
for each contribution to this cell. A missing child has value one. The
machine performs both multiplications and all additions, normalizing every
result. It takes the operands in the given order. Reading the old table
and arranging these operands is separate.
-/
namespace IntervalSums.Machine.GramDot
open Flow Flow.TreeGram
open Enumerate (Input)

variable {S T Q R : Type} (G : System S T) (A : Automaton T Q)
    [Fintype S] [Fintype T] [Fintype Q] [DecidableEq S] [DecidableEq Q]

def termTriples (qs : Input Q) (D : Table (S × Q)) (q : Q) (t : T) : List Triple.Term :=
  match G.kids t with
  | .leaf => [(A.leaf t q,1,1)]
  | .unary i => qs.data.map fun a => (A.unary t q a, 1, (D.read (i,a)).val)
  | .split i j => qs.data.flatMap fun a => qs.data.map fun b =>
      (A.split t q a b, (D.read (i,a)).val, (D.read (j,b)).val)

def cellTriples (ts : Input T) (qs : Input Q) (d : ℕ) (s : S) (q : Q) : List Triple.Term :=
  ts.data.flatMap fun t =>
    if G.src t = s then termTriples G A qs (table G A d) q t else []

omit [Fintype S] [Fintype T] [Fintype Q] in
theorem map_term (qs : Input Q) (D : Table (S × Q)) (q : Q) (t : T) :
    (termTriples G A qs D q t).map Triple.pair = termPairs G A qs D q t := by
  rw [termTriples,termPairs]
  cases G.kids t <;> simp [List.map_flatMap,Function.comp_def,Triple.pair]

theorem map_cell (ts : Input T) (qs : Input Q) (d : ℕ) (s : S) (q : Q) :
    (cellTriples G A ts qs d s q).map Triple.pair = cellPairs G A ts qs d s q := by
  unfold cellTriples cellPairs
  rw [List.map_flatMap]
  apply congrArg (fun f => ts.data.flatMap f)
  funext t
  split
  · exact map_term G A qs _ q t
  rfl

theorem total_cell (ts : Input T) (qs : Input Q) (d : ℕ) (s : S) (q : Q) :
    Triple.total (cellTriples G A ts qs d s q) =
      ((table G A (d+1)).read (s,q)).val := by
  rw [Triple.total,map_cell,cell_dot]

def tripleBound (w k : ℕ) := k*(12*w+22)+1

theorem triple_input_bound (ps : List Triple.Term) {w k : ℕ} (hk : ps.length ≤ k)
    (hw : ∀ p ∈ ps, Fits w p.1 ∧ Fits w p.2.1 ∧ Fits w p.2.2) :
    (Triple.input ps).length ≤ tripleBound w k := by
  rw [Triple.input_codec, tripleBound]
  let code := Codec.rat.prod (Codec.rat.prod Codec.rat)
  have h (p : Triple.Term) (hp : p ∈ ps) : (code.encode p).length ≤ 12*w+21 := by
    obtain ⟨hl,hm,hr⟩ := hw p hp
    have := fits_length hl
    have := fits_length hm
    have := fits_length hr
    change (ratField p.1 ++ (ratField p.2.1 ++ ratField p.2.2)).length ≤ _
    rw [List.length_append,List.length_append]
    omega
  exact (code.length_list_le ps h).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)

variable [DecidablePred G.root]
  (B : Automaton T R) [Fintype R] [DecidableEq R] {D b N r : ℕ}

theorem triples_length (hA : Data G A D b) (hB : Data G B D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (ts : Input T) (qs : Input (Q × R)) (d : ℕ) (s : S) (q : Q × R) :
    (Triple.input (cellTriples G (A.tensor B) ts qs d s q)).length ≤
      tripleBound (8*r*(N+1)) (ts.data.length * pairBound qs.data.length) := by
  have hc := cell_length G (A.tensor B) ts qs d s q
  rw [← map_cell,List.length_map] at hc
  apply triple_input_bound _ hc
  intro p hp
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hp
  have hf {x : ℚ} (h : Intermediate G (A.tensor B) d x) :=
    entry_intermediate_fits hA hB C hr d h
  have h₁ : Fits (8*r*(N+1)) 1 := by
    simp [Fits]
    exact Nat.pow_pos (by decide)
  split at ht
  · rw [termTriples] at ht
    cases he : G.kids t with
    | leaf =>
      rw [he,List.mem_singleton] at ht
      subst p
      exact ⟨hf (.coefficient (.leaf ..)),h₁,h₁⟩
    | unary i =>
      rw [he] at ht
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨hf (.coefficient (.unary ..)),h₁,hf (.read _)⟩
    | split i j =>
      rw [he] at ht
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨hf (.coefficient (.split ..)),hf (.read _),hf (.read _)⟩
  contradiction

/-- All arithmetic of one tensor table cell. The state orders refer to
the input grammar and the automata, independently of the size of the
accepted language. -/
theorem cell_from_factors (hA : Data G A D b) (hB : Data G B D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (ts : Input T) (qs : Input (Q × R)) (d : ℕ) (s : S) (q : Q × R) :
    Triple.Computes (cellTriples G (A.tensor B) ts qs d s q)
      ((table G (A.tensor B) (d+1)).read (s,q)).val
      (tripleBound (8*r*(N+1)) (Fintype.card T * pairBound (Fintype.card Q * Fintype.card R))) := by
  apply Triple.computes (total_cell ..)
  have h := triples_length G A B hA hB C hr ts qs d s q
  rwa [length_order, length_order, Fintype.card_prod] at h

end IntervalSums.Machine.GramDot
