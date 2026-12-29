/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous lists for several streams

Each query uses a specified subset of the streams. A joint entry stores
one index per stream. Its price bound pays only for incidences between
queries and streams. The streams can overlap or depend on the same word.
-/

namespace IntervalSums.CutStreams
open CutEntry CutLists Finset

variable {I J : Type} {h n K B : ℕ}

/-- The error of one query is the number of failed tests on its own streams. -/
def errors (S : I → Finset J) (lev : J → I → ℕ) (cap : J → ℕ → ℕ) (a b : I → ℕ)
    (E : J → Events h) (z : ℕ → J → Pair I) (i : I) :=
  ∑ r ∈ S i, CutLists.errors (lev r) (cap r) a b (E r) (fun j => z j r) i

variable [Fintype J] [DecidableEq J]

/-- Every index tuple contributes one entry, counting duplicates.
The default is never used when all component lists have length 2^B. -/
noncomputable def product (B : ℕ) (L : J → List (Pair I)) : List (J → Pair I) :=
  (univ : Finset (J → Fin (2^B))).toList.map fun t r => (L r).getD (t r).val (0,0)

theorem length_product (B : ℕ) (L : J → List (Pair I)) :
    (product B L).length = 2^(Fintype.card J * B) := by
  rw [product, List.length_map, length_toList, card_univ, Fintype.card_fun,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm]

theorem mem_product {L : J → List (Pair I)} (hl : ∀ r, (L r).length = 2^B)
    (x : J → Pair I) : x ∈ product B L ↔ ∀ r, x r ∈ L r := by
  constructor
  · intro hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    intro r
    have hi : (t r).val < (L r).length := by rw [hl]; exact (t r).isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  · intro hx
    have pick (r : J) : ∃ t : Fin (2^B), (L r).getD t.val (0,0) = x r := by
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem (hx r)
      refine ⟨⟨i, hi.trans_eq (hl r)⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact he
    choose t ht using pick
    exact List.mem_map.mpr ⟨t, by simp, funext ht⟩

noncomputable section

/-- Keeping the same input rows on every stream makes it enough to
give price zero to incidences outside the query's specified subset. -/
def price (S : I → Finset J) (ω : I → ℝ) (r : J) (i : I) :=
  if r ∈ S i then ω i else 0

variable [Fintype I]

theorem incidence_sum (S : I → Finset J) (ω : I → ℝ) (f : J → I → ℝ) :
    ∑ r, ∑ i, price S ω r i * f r i = ∑ i, ω i * ∑ r ∈ S i, f r i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [price, ite_mul, zero_mul, ← sum_filter, mul_sum]
  have hs : (univ.filter fun r => r ∈ S i) = S i := by ext; simp
  rw [hs]

theorem total_price (S : I → Finset J) (ω : I → ℝ) :
    ∑ r, ∑ i, price S ω r i = ∑ i, ω i * ((S i).card : ℝ) := by
  simpa using incidence_sum S ω (fun _ _ => 1)

/-- The lists and caps are fixed before the choice of the joint event
family. The small charge is for a chosen history through those lists. -/
def Guarantee (n h bits : ℕ) (S : I → Finset J) (ω : I → ℝ) (ρ : ℝ)
    (lev : J → I → ℕ) (cap : J → ℕ → ℕ) (a b : I → ℕ)
    (L : ℕ → List (J → Pair I)) : Prop :=
  (∀ j, (L j).length = 2^bits) ∧
  (∀ j, ∀ x ∈ L j, ∀ r i, (x r).1 i ≤ cap r (lev r i) ∧ (x r).2 i ≤ cap r (lev r i)) ∧
  ∀ E : J → Events h, (∀ r, Bounded n (E r)) →
    ∃ z : ℕ → J → Pair I, (∀ j, z j ∈ L j) ∧
      ∑ i, ω i * (errors S lev cap a b E z i : ℝ) ≤ ρ * ∑ i, ω i * ((S i).card : ℝ)

theorem product_guarantee (S : I → Finset J) (ω : I → ℝ) {ρ : ℝ}
    (lev : J → I → ℕ) (cap : J → ℕ → ℕ) (a b : I → ℕ)
    (L : J → ℕ → List (Pair I))
    (hL : ∀ r, ListGuarantee n h B (price S ω r) ρ (lev r) (cap r) a b (L r)) :
    Guarantee n h (Fintype.card J * B) S ω ρ lev cap a b
      (fun j => product B (fun r => L r j)) := by
  have hm (j : ℕ) (x : J → Pair I) :
      x ∈ product B (fun r => L r j) ↔ ∀ r, x r ∈ L r j :=
    mem_product (fun r => (hL r).1 j) x
  refine ⟨fun _ => length_product _ _, ?_, ?_⟩
  · intro j x hx r
    exact (hL r).2.1 j _ ((hm j x).mp hx r)
  intro E he
  choose z hz hc using fun r => (hL r).2.2 (E r) (he r)
  refine ⟨fun j r => z r j, fun j => (hm j _).mpr (fun r => hz r j), ?_⟩
  have hsum := sum_le_sum (s := univ) (fun r _ => hc r)
  rw [← mul_sum, total_price,
    incidence_sum S ω (fun r i => (CutLists.errors (lev r) (cap r) a b (E r) (z r) i : ℝ))]
    at hsum
  simpa only [errors, Nat.cast_sum] using hsum

/-- Corollary 8, the list and weighted failure guarantees. The bit
length counts every stream, while the error charge for query i scales
with the number of streams in S i. No disjointness is assumed. -/
theorem simultaneous [Nonempty I] (S : I → Finset J) (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hρ : 0 < ρ) (lev : J → I → ℕ) (cap : J → ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ r i, lev r i ≤ h) (hc : ∀ r t, t ≤ h → 0 < cap r t)
    (hK : ∀ r t, t ≤ h → cap r t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n) :
    ∃ L, Guarantee n h
      (Fintype.card J * (2*K * CutCode.rankBits ⌈24 * (K : ℝ) / ρ⌉₊ (Fintype.card I) h))
      S ω ρ lev cap a b L := by
  have hp (r : J) (i : I) : 0 ≤ price S ω r i := by
    unfold price
    split
    · exact hω i
    · exact le_rfl
  choose L hL using fun r => counter_lists (price S ω r) (hp r) hρ
    (lev r) (cap r) a b (hl r) (hc r) (hK r) hab hbn
  exact ⟨_, product_guarantee S ω lev cap a b L hL⟩

omit [Fintype J] [DecidableEq J] in
/-- If each query inspects at most q streams, the charge bound is
independent of how many other streams the lists support. -/
theorem Guarantee.bounded_degree {S : I → Finset J} {ω : I → ℝ} {ρ : ℝ}
    {lev : J → I → ℕ} {cap : J → ℕ → ℕ} {a b : I → ℕ} {L : ℕ → List (J → Pair I)}
    (H : Guarantee n h B S ω ρ lev cap a b L)
    (hω : ∀ i, 0 ≤ ω i) (hρ : 0 ≤ ρ) (q : ℕ) (hq : ∀ i, (S i).card ≤ q)
    (E : J → Events h) (he : ∀ r, Bounded n (E r)) :
    ∃ z : ℕ → J → Pair I, (∀ j, z j ∈ L j) ∧
      ∑ i, ω i * (errors S lev cap a b E z i : ℝ) ≤ ρ * q * ∑ i, ω i := by
  obtain ⟨z,hz,hc⟩ := H.2.2 E he
  refine ⟨z,hz,hc.trans ?_⟩
  rw [mul_assoc, mul_comm (q : ℝ), sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hq i)) (hω i)) hρ

end
end IntervalSums.CutStreams
