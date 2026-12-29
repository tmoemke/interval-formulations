/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTreeInsert
public import IntervalSums.FlowSolveOrdinary
public import IntervalSums.MachineDotWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Width of every intermediate dynamic-programming table

The input contains the full rule list, in arbitrary order. A bound on
the size of valid subtrees suffices, even if an optimal subtree is never
extended to an accepted root.
-/
namespace IntervalSums.Machine.TreeDP.Data
open Flow
variable {S T : Type} (d : Data S T)

def input := Frame.encode (table d.key d.states.data) (table d.rule d.rules)
def size := d.input.length
def Bounded (n : Nat) := ∀ s x, d.G.Valid s x → x.nodes ≤ n

theorem states_le : d.states.data.length ≤ d.size := by
  have he := rows_length (d.states.data.map d.key)
  rw [List.length_map] at he
  rw [size,input,Frame.length_encode,table]
  omega

theorem key_le (s : S) : (d.key s).length ≤ d.size := by
  have := entry_length d.key (d.states.complete s)
  rw [size,input,Frame.length_encode]
  omega

theorem rule_le (t : T) : (d.rule t).length ≤ d.size := by
  rw [size,input,Frame.length_encode]
  exact (entry_length d.rule (d.complete t)).trans (Nat.le_add_left _ _)

theorem message_le (t : T) : (d.message t).length ≤ d.size := by
  have := d.rule_le t
  simp only [rule,Height.encode,payload,Frame.length_encode] at this
  omega

theorem price_le (t : T) : Dot.width (d.price t) + 1 ≤ d.size := by
  have := d.rule_le t
  have := Dot.encoded_lower (d.price t)
  simp only [rule,Height.encode,payload,Frame.length_encode] at *
  omega

theorem emit_le (x : Flow.Tree T) : (emit d.message x).length ≤ x.nodes * d.size := by
  induction x with
  | leaf t => simpa [emit,Tree.nodes] using d.message_le t
  | unary t x ih =>
    rw [emit,List.length_append,Tree.nodes,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (d.message_le t)
  | split t x y ih jh =>
    rw [emit,List.length_append,List.length_append,Tree.nodes,Nat.succ_mul,
      Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add (Nat.add_le_add ih jh) (d.message_le t)

theorem score_le (x : Flow.Tree T) :
    Dot.width (x.score d.price) + 1 ≤ x.nodes * d.size := by
  induction x with
  | leaf t => simpa [Tree.score,Tree.nodes] using d.price_le t
  | unary t x ih =>
    rw [Tree.score,Tree.nodes,Nat.succ_mul]
    have := Dot.width_add (d.price t) (x.score d.price)
    have := d.price_le t
    omega
  | split t x y ih jh =>
    rw [Tree.score,Tree.nodes,Nat.succ_mul,Nat.add_mul]
    have := Dot.width_add (d.price t) (x.score d.price + y.score d.price)
    have := Dot.width_add (x.score d.price) (y.score d.price)
    have := d.price_le t
    omega

def cellSize (s n : Nat) := 9*(n*s)+18

variable {n : Nat}

theorem cell_le (h : d.Bounded n) {P : Flow.Tree T → Prop}
    (hv : ∀ x, P x → ∃ s, d.G.Valid s x)
    {e : System.Entry T Rat} (hb : System.Best d.price P e) :
    (encode (view d.message e)).length ≤ cellSize d.size n := by
  rcases e with _|⟨x,r⟩
  · have hh : (encode (view d.message none)).length = 18 := by rfl
    rw [hh,cellSize]
    omega
  · obtain ⟨hp,rfl,_⟩ := hb
    obtain ⟨s,hs⟩ := hv x hp
    have := Nat.mul_le_mul_right d.size (h s x hs)
    have := Dot.encoded_upper (x.score d.price)
    have := d.score_le x
    have := d.emit_le x
    simp only [encode,view,Option.map_some,Option.isSome_some,score,word,Option.getD_some,
      Frame.length_encode,List.length_cons,List.length_nil,cellSize]
    omega

def storeSize (s n : Nat) :=
  2*(s*(2*(2*s+1+cellSize s n)+1))+1+cellSize s n

theorem store_le (h : d.Bounded n) (l : List T)
    (hd : d.G.Descending l) (hc : d.G.ClosedBelow l) :
    (d.store (d.scan l)).length ≤ storeSize d.size n := by
  letI := d.eq
  letI := d.root
  have hg : d.G.Good d.price l (d.scan l) := d.G.scan_good _ _ hd hc
  rw [store,Frame.length_encode,storeSize]
  apply Nat.add_le_add _ (d.cell_le h (fun x hx => ⟨_,hx.1.2⟩) hg.answer)
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  rw [rows,assoc,table]
  apply Nat.le_trans (rows_bound _ (2*d.size+1+cellSize d.size n) ?_)
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ d.states_le
  · intro _ ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    rw [Frame.length_encode]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (d.key_le s)) _)
      (d.cell_le h (fun x hx => ⟨s,hx.1⟩) (hg.lookup s))

end IntervalSums.Machine.TreeDP.Data
