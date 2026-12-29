/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderAgreement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the unexpanded grammar and reader input

Use a common upper bound on the four cardinalities and the bit length
of an individual rational coefficient. No product automaton is part of
the input, and only the bit length of coefficients is charged.
-/
namespace IntervalSums.Machine.ReaderData
open Enumerate (Input)
open Flow Flow.TreeGram

def block (m k : Nat) := m*(2*k+1)
def requestCount (k : Nat) := k*((k+1)*(k+1))
def cellSize (k : Nat) := 2*(2*k+1+2*(3+3*k+1)+1+(3+3*k+1))+1+k
def vertexSize (k : Nat) :=
  2*(3*k+1)+1+(2*k+1+block (requestCount k) (cellSize k))
def grammarSize (k : Nat) := 2*block k (2*k+2)+1+
  (2*block k (2*k+1+(2*k+1+(2*(3+k)+1+(3+k))))+1+
    block k (block k (vertexSize k)))

theorem table_le {α : Type} (e : α → Tape) (l : List α) {m k : Nat}
    (hm : l.length ≤ m) (hk : ∀ a, (e a).length ≤ k) :
    (Machine.table e l).length ≤ block m k := by
  apply Nat.le_trans (rows_bound _ k ?_)
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ hm
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact hk _

theorem number_le {α : Type} [DecidableEq α] (l : Input α) (a : α) {k : Nat}
    (h : l.data.length ≤ k) : (number l a).length ≤ k := by
  rw [number,length_ticks]
  exact List.idxOf_le_length.trans h

theorem child_le {α : Type} (f : α → Tape) {k : Nat} (h : ∀ a, (f a).length ≤ k)
    (a : Option α) : (Named.child (a.map f)).length ≤ 3+k := by
  cases a with
  | none => simp [Named.child]
  | some a =>
    have := h a
    simp only [Named.child,Option.map_some,Option.getD_some,Frame.length_encode,
      List.length_cons,List.length_nil]
    omega

variable {S T C D : Type} [DecidableEq S] [DecidableEq T]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i, Input (Q i)) (ks : Input (Signed.Fields C D))
    [DecidableEq C] [DecidableEq D]
    {k : Nat}

omit [DecidablePred G.root] in
theorem rule_le (hs : ss.data.length ≤ k) (ht : ts.data.length ≤ k) (t : T) :
    (rule (toRule G ts ss t)).length ≤ 2*k+1+(2*k+1+(2*(3+k)+1+(3+k))) := by
  have ha := number_le ts t ht
  have hb := number_le ss (G.src t) hs
  rw [toRule]
  cases G.kids t with
  | leaf => simp [rule,Named.child]; omega
  | unary a =>
    have := number_le ss a hs
    simp [rule,Named.child]
    omega
  | split a b =>
    have := number_le ss a hs
    have := number_le ss b hs
    simp [rule,Named.child]
    omega

omit [DecidableEq T] in
theorem stamp_le (hm : ks.data.length ≤ k) (hq : ∀ i, (qs i).data.length ≤ k)
    (i : Signed.Fields C D) (q : Q i) : (stamp qs ks i q).length ≤ 3*k+1 := by
  have := number_le ks i hm
  have := number_le (qs i) q (hq i)
  rw [stamp,Frame.length_encode]
  omega

variable [Fintype S] [Fintype T] [∀ i, Fintype (Q i)]
    {d b N r : Nat} (h : ∀ i, Data G (A i) d b) (c : Capacity G N)
    (hr : b ≤ 2^r) (hw : 4*(r*4*(N+1))+7 ≤ k)

include h c hr hw in
omit [DecidableEq T] [DecidableEq C] [DecidableEq D] in
theorem weight_le (i : Signed.Fields C D) (q : Q i) (v : Request T (Q i)) :
    (ratField (weight (A i) q v)).length ≤ k := by
  apply Nat.le_trans _ hw
  apply fits_length
  apply (h i).intermediate_fits c hr 0
  rcases v with ⟨t,(_|a),(_|b)⟩
  · exact .coefficient (.leaf ..)
  · exact .coefficient (.unary ..)
  · exact .zero
  · exact .coefficient (.split ..)

include h c hr hw in
theorem state_le (hm : ks.data.length ≤ k) (ht : ts.data.length ≤ k)
    (hq : ∀ i, (qs i).data.length ≤ k) (i : Signed.Fields C D) (q : Q i) :
    (vertex (state A ts qs ks i q)).length ≤ vertexSize k := by
  have hn := stamp_le qs ks hm hq i q
  have hf := (fits_length ((h i).intermediate_fits c hr 0 (.coefficient (.final q)))).trans hw
  simp only [vertex,state,encodeVertex,Frame.length_encode,vertexSize]
  apply Nat.add_le_add (by omega)
  apply Nat.add_le_add (by omega)
  simp only [Machine.table,List.map_map]
  apply table_le (fun v => pairKey id ratField
    (address ts (stamp qs ks i) v,weight (A i) q v))
  · simp only [requests,prodOrder,List.length_product,optOrder,List.length_cons,List.length_map]
    exact Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.succ_le_succ (hq i)) (Nat.succ_le_succ (hq i)))
  · intro v
    have := number_le ts v.1 ht
    have := child_le _ (stamp_le qs ks hm hq i) v.2.1
    have := child_le _ (stamp_le qs ks hm hq i) v.2.2
    have := weight_le G A h c hr hw i q v
    simp only [pairKey,id_eq,address,key,Frame.length_encode,cellSize]
    omega

include h c hr hw in
theorem input_le (hs : ss.data.length ≤ k) (hm : ks.data.length ≤ k) (ht : ts.data.length ≤ k)
    (hq : ∀ i, (qs i).data.length ≤ k) :
    (input (data G A ts ss qs ks)).length ≤ grammarSize k := by
  simp only [input,data,Frame.length_encode,grammarSize,Machine.table,List.map_map]
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 _) _)
  · apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 _) _)
    · apply table_le (reader ∘ toReader A ts qs ks) _ hm
      intro i
      simp only [Function.comp_apply,reader,toReader,Machine.table,List.map_map]
      exact table_le _ _ (hq i) (state_le G A ts qs ks h c hr hw hm ht hq i)
    · exact table_le _ _ ht (rule_le G ts ss hs ht)
  · apply table_le (node ∘ toNode G ss) _ hs
    intro s
    have := number_le ss s hs
    simp only [Function.comp_apply,node,pairKey,id_eq,toNode,Frame.length_encode,
      List.length_cons,List.length_nil]
    omega

end IntervalSums.Machine.ReaderData
