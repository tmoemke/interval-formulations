/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPCharges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A uniform width certificate for every book with bounded derivation size

Every final and transition coefficient occurs explicitly in the reader
input. The individual rows give a common denominator even when the
readers use unrelated scales. The three cardinalities governing sums in
the recurrence are bounded by the lengths of the corresponding tables.
-/
namespace IntervalSums.Machine.ReaderData
open Enumerate (Input)
open Flow Flow.TreeGram

variable {S T C D : Type} [DecidableEq S] [DecidableEq T]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i, Input (Q i)) (ks : Input (Signed.Fields C D))
    [DecidableEq C] [DecidableEq D]

local notation "book" => data G A ts ss qs ks

theorem state_mem (i : Signed.Fields C D) (q : Q i) {v : ℚ}
    (h : v ∈ coefficients (state A ts qs ks i q)) :
    v ∈ values book := by
  apply List.mem_flatMap.mpr
  refine ⟨toReader A ts qs ks i,List.mem_map_of_mem (ks.complete i),?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨state A ts qs ks i q,List.mem_map_of_mem ((qs i).complete q),h⟩

theorem weight_mem (i : Signed.Fields C D) (q : Q i) (v : Request T (Q i)) :
    weight (A i) q v ∈ values book := by
  apply state_mem G A ts ss qs ks i q
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨(address ts (stamp qs ks i) v,weight (A i) q v),
    List.mem_map_of_mem ((requests ts (qs i)).complete v),List.mem_cons_self⟩

theorem autoWeights (i : Signed.Fields C D) :
    Weights (A i) (common (values book)) (2^(size book + size book)) := by
  have hw := fun q v => common_bound (charge_le book) (weight_mem G A ts ss qs ks i q v)
  exact ⟨fun t q => hw q (t,none,none),fun t q a => hw q (t,none,some a),
    fun t q a b => hw q (t,some a,some b),
    fun q => common_bound (charge_le book) (state_mem G A ts ss qs ks i q List.mem_cons_self)⟩

variable [Fintype S] [Fintype T] [∀ i, Fintype (Q i)]

theorem card_rows {B E : Type} [Fintype B] (l : Input B) (e : E → Tape) (f : B → E) :
    Fintype.card B ≤ (table e (l.data.map f)).length := by
  have h := rows_length ((l.data.map f).map e)
  rw [List.length_map,List.length_map,GramDot.length_order] at h
  exact h

theorem autoData (i : Signed.Fields C D) :
    Data G (A i) (common (values book)) (2^(size book + size book)) := by
  have h : 2^size book ≤ 2^(size book + size book) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hc : size book ≤ 2^(size book + size book) := Nat.lt_two_pow_self.le.trans h
  refine ⟨common_pos _,(common_le _).trans ((Nat.pow_le_pow_right (by decide)
    (charge_le book)).trans h),?_,?_,?_,autoWeights G A ts ss qs ks i⟩
  · apply (card_rows ss node (toNode G ss)).trans
    apply Nat.le_trans _ hc
    simp only [size,input,data,Frame.length_encode]
    omega
  · apply (card_rows ts rule (toRule G ts ss)).trans
    apply Nat.le_trans _ hc
    simp only [size,input,data,Frame.length_encode]
    omega
  · apply (card_rows (qs i) vertex (state A ts qs ks i)).trans
    apply Nat.le_trans _ hc
    have hz := entry_length reader (List.mem_map_of_mem
      (f := toReader A ts qs ks) (ks.complete i))
    apply hz.trans
    simp only [size,input,data,Frame.length_encode]
    omega

theorem autoWidth {N : ℕ} (h : Capacity G N) :
    AllGram.Width G A (8 * (size book + size book) * (N+1)) :=
  fun i j _ _ => entry_intermediate_fits (autoData G A ts ss qs ks i)
    (autoData G A ts ss qs ks j) h le_rfl _

end IntervalSums.Machine.ReaderData
