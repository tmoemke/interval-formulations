/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutSize
public import IntervalSums.CutConstruct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Width of the graph enumerated for a signed objective

We count the list produced by the executable, including filtered-out
edges. Unlike an abstract cardinality, this count depends on the number
of occurrences in the supplied lists of coordinates and original arcs.
For duplicate-free orders it agrees with the graph bound. These are
lengths, without any charge for evaluating the rewards or the recurrence.
-/

namespace IntervalSums.CutSize
open Lower CutParameters CutLocal CutGraph CutPaths


variable {N u n m d B : ℕ} {ε : ℚ} {Q : ℝ} {C G : Type}

noncomputable def signedBudget (N d : ℕ) (Q : ℝ) :=
  (N:ℝ) ^ (6670 * (d*Q*logTwo (2*d*Q)))

theorem signed_rate (hN : 2 ≤ N) (hd : 1 ≤ d) (hQ : 1 ≤ Q) :
    bound N d Q (term d 1 Q) ≤ signedBudget N d Q := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
  have hh := mul_le_mul_of_nonneg_left (signed_term hd hQ)
    (show 0 ≤ d*Q by positivity)
  linarith

def signedWidth (m d u : ℕ) (ε : ℚ) : ℕ :=
  CutConstruct.width m d (CutDyadic.height u) (CutDyadic.resolution ε) (ε/4)

theorem signed_width_eq (m d u : ℕ) (ε : ℚ) :
    signedWidth m d u ε = bits m d (height u) (resolution ε) ((ε:ℝ)/4) := by
  rw [signedWidth,CutConstruct.width_eq,CutDyadic.height_eq,CutDyadic.resolution_eq]
  push_cast
  rfl

theorem signed_width (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (hε : 0 < ε) (h1 : ε ≤ 1) :
    Digits N (signedWidth m d u ε) (1/(ε:ℝ)) (term d 1 (1/(ε:ℝ))) := by
  rw [signed_width_eq]
  exact digits_signed hN hu hm hd (by exact_mod_cast hε) (by exact_mod_cast h1)

variable [Fintype C] [Fintype G] [DecidableEq C] [Nonempty C]

theorem signed_rows (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N) (hn : n+1 ≤ N)
    (hG : Fintype.card G ≤ N) (hε : 0 < ε) (h1 : ε ≤ 1) :
    let b := signedWidth m (Fintype.card C) u ε
    (Fintype.card (Fin (n+1) × Edge G C u b):ℝ) + 1 ≤
      signedBudget N (Fintype.card C) (1/(ε:ℝ)) := by
  have hd : 1 ≤ Fintype.card C := Fintype.card_pos
  have hQ : 1 ≤ 1/(ε:ℝ) := (one_le_div (by exact_mod_cast hε)).mpr (by exact_mod_cast h1)
  exact (rows G C hN hu hn hG hQ (term_one hd hQ) (signed_width hN hu hm hd hε h1)).trans
    (signed_rate hN hd hQ)


private theorem order_length {A : Type} [Fintype A] {xs : List A} (h : xs.Nodup)
    (enum : ∀ a, a ∈ xs) : xs.length = Fintype.card A := by
  classical
  have he : xs.toFinset = Finset.univ := by ext a; simp [enum a]
  rw [← List.toFinset_card_of_nodup h,he,Finset.card_univ]

omit [Nonempty C] in
theorem edge_count (u B : ℕ) {cs : List C} {gs : List G}
    (hc : cs.Nodup) (hg : gs.Nodup) (hcs : ∀ c, c ∈ cs) (hgs : ∀ g, g ∈ gs) :
    (Enumeration.edges u B cs gs).length = Fintype.card (Edge G C u B) := by
  rw [Enumeration.edges_length,card_edge,order_length hc hcs,order_length hg hgs]

/-- Every step of the recurrence has the same candidate list. This bound
counts its entries before any call to the original-graph test. -/
theorem signed_edges {cs : List C} {gs : List G}
    (hc : cs.Nodup) (hg : gs.Nodup) (hcs : ∀ c, c ∈ cs) (hgs : ∀ g, g ∈ gs)
    (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N) (hn : n+1 ≤ N)
    (hG : Fintype.card G ≤ N) (hε : 0 < ε) (h1 : ε ≤ 1) :
    let b := signedWidth m (Fintype.card C) u ε
    (((n+1)*(Enumeration.edges u b cs gs).length:ℕ):ℝ) + 1 ≤
      signedBudget N (Fintype.card C) (1/(ε:ℝ)) := by
  intro b
  rw [edge_count u b hc hg hcs hgs]
  have hw := signed_rows (C := C) hN hu hm hn hG hε h1
  dsimp only at hw
  rwa [Fintype.card_prod, Fintype.card_fin] at hw

end IntervalSums.CutSize
