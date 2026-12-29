/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorSearch
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A transcript on an ancestor-closed family of pivots

Each retained pivot searches using only the inclusive bounds inherited
from its ancestors. The callback may answer arbitrarily. In-order output
is still monotone. The width and capacity bounds for each search level
are derived from the tree.
-/

namespace IntervalSums.Anchor.Search
open Finset

inductive Requests where
  | empty
  | pivot (test : ℕ → Bool) (left right : Requests)

namespace Requests

/-- Each maximal retained path must end at one of the selected pivots. -/
def ends : Requests → ℕ
  | .empty => 0
  | .pivot _ a b => max 1 (a.ends + b.ends)

def height : Requests → ℕ
  | .empty => 0
  | .pivot _ a b => max a.height b.height + 1

def answer (t : ℕ → Bool) (l h : ℕ) := findBin t (Nat.clog 2 (h-l+1)) l h

theorem answer_exact (test : ℕ → Bool) {l h x : ℕ}
    (ht : ∀ j, l ≤ j → j < h → (test j = true ↔ x ≤ j))
    (hx : l ≤ x ∧ x ≤ h) : answer test l h = x :=
  truthful test ht hx (Nat.le_pow_clog (by decide) _)

def output : Requests → ℕ → ℕ → List ℕ
  | .empty, _, _ => []
  | .pivot t a b, l, h =>
    let p := answer t l h
    a.output l p ++ p :: b.output p h

theorem output_spec (x : Requests) {l h : ℕ} (hl : l ≤ h) :
    (x.output l h).Pairwise (· ≤ ·) ∧ ∀ i ∈ x.output l h, l ≤ i ∧ i ≤ h := by
  induction x generalizing l h with
  | empty => simp [output]
  | pivot t a b ha hb =>
    have hp : l ≤ answer t l h ∧ answer t l h ≤ h := in_range t _ hl
    obtain ⟨hl₁, hl₂⟩ := ha hp.1
    obtain ⟨hr₁, hr₂⟩ := hb hp.2
    simp only [output, List.pairwise_append, List.pairwise_cons, List.mem_cons,
      List.mem_append]
    refine ⟨⟨hl₁, ⟨fun i hi => (hr₂ i hi).1, hr₁⟩, ?_⟩, ?_⟩
    · rintro i hi j (rfl | hj)
      · exact (hl₂ _ hi).2
      · exact (hl₂ _ hi).2.trans (hr₂ _ hj).1
    · rintro i (hi | rfl | hi)
      · exact ⟨(hl₂ _ hi).1, (hl₂ _ hi).2.trans hp.2⟩
      · exact hp
      · exact ⟨hp.1.trans (hr₂ _ hi).1, (hr₂ _ hi).2⟩

/-- The list of range excesses at a given depth. -/
def widths : Requests → ℕ → ℕ → ℕ → List ℕ
  | .empty, _, _, _ => []
  | .pivot _ _ _, l, h, 0 => [h-l]
  | .pivot t a b, l, h, j+1 =>
    let p := answer t l h
    a.widths l p j ++ b.widths p h j

theorem widths_spec (x : Requests) (i : ℕ) {l h : ℕ} (hl : l ≤ h) :
    (x.widths l h i).sum ≤ h-l ∧
    (x.widths l h i).length ≤ 2^i ∧ (x.widths l h i).length ≤ x.ends := by
  induction x generalizing l h i with
  | empty => simp [widths]
  | pivot t a b ha hb =>
    cases i with
    | zero => simp [widths, ends]
    | succ i =>
      have hp : l ≤ answer t l h ∧ answer t l h ≤ h := in_range t _ hl
      obtain ⟨h₁,h₂,h₃⟩ := ha i hp.1
      obtain ⟨h₄,h₅,h₆⟩ := hb i hp.2
      simp only [widths, List.sum_append, List.length_append, ends, pow_succ]
      omega

theorem widths_end (x : Requests) {i : ℕ} (hi : x.height ≤ i) (l h : ℕ) :
    x.widths l h i = [] := by
  induction x generalizing i l h with
  | empty => rfl
  | pivot t a b ha hb =>
    rw [height] at hi
    cases i with
    | zero => omega
    | succ i =>
      simp only [widths, ha (i := i) (by omega), hb (i := i) (by omega), List.append_nil]

variable {m s b l h : ℕ} (x : Requests)

def level (hl : l ≤ h) (hh : h-l ≤ 2^m) (hs : x.ends ≤ s) (i : ℕ) :
    Level (2^m) (min (2^i) s) where
  active := (x.widths l h i).length
  capacity := le_min (x.widths_spec i hl).2.1 ((x.widths_spec i hl).2.2.trans hs)
  excess := (x.widths l h i).get
  total := by
    rw [← List.sum_ofFn, List.ofFn_get]
    exact (x.widths_spec i hl).1.trans hh

def walkCount : Requests → ℕ → ℕ → ℕ
  | .empty, _, _ => 0
  | .pivot t a b, l, h =>
    Nat.clog 2 (h-l+1) + (a.walkCount l (answer t l h) + b.walkCount (answer t l h) h)

def widthCost (v : List ℕ) := (v.map (fun e => Nat.clog 2 (e+1))).sum

theorem walks_eq (hm : x.height ≤ m) (l h : ℕ) :
    x.walkCount l h = ∑ i ∈ range m, widthCost (x.widths l h i) := by
  induction x generalizing m l h with
  | empty => simp [walkCount, widthCost, widths]
  | pivot t a b ha hb =>
    rw [height] at hm
    cases m with
    | zero => omega
    | succ m =>
      rw [walkCount, ha (m := m) (by omega), hb (m := m) (by omega), sum_range_succ']
      simp only [widthCost, widths, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, sum_add_distrib]
      omega

theorem walks_le (hm : x.height ≤ m) (hl : l ≤ h) (hh : h-l ≤ 2^m)
    (hs : x.ends ≤ s) (hs' : 0 < s) (hb : 2^m ≤ s*2^b) :
    x.walkCount l h ≤ s*(b+2)^2 := by
  rw [x.walks_eq hm]
  apply le_trans _ (comparison_count hs' hb (x.level hl hh hs))
  apply sum_le_sum
  intro i _
  unfold widthCost Level.cost
  change _ ≤ ∑ j : Fin (x.widths l h i).length, Nat.clog 2 ((x.widths l h i).get j + 1)
  rw [← List.sum_ofFn]
  change _ ≤ (List.ofFn ((fun e => Nat.clog 2 (e+1)) ∘ (x.widths l h i).get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

theorem length_eq (hm : x.height ≤ m) (l h : ℕ) :
    (x.output l h).length = ∑ i ∈ range m, (x.widths l h i).length := by
  induction x generalizing m l h with
  | empty => simp [output, widths]
  | pivot t a b ha hb =>
    rw [height] at hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [output, List.length_append, List.length_cons]
      rw [ha (m := m) (by omega), hb (m := m) (by omega), sum_range_succ']
      simp only [widths, List.length_append, List.length_singleton, sum_add_distrib]
      omega

theorem length_le (hm : x.height ≤ m) (hl : l ≤ h) (hs : x.ends ≤ s)
    (hs' : 0 < s) (hb : 2^m ≤ s*2^b) :
    (x.output l h).length ≤ s * (b+2) := by
  rw [x.length_eq hm]
  apply early_levels hs' hb
  intro i _
  have hh := x.widths_spec i hl
  exact ⟨hh.2.1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)), hh.2.2.trans hs⟩

theorem total_budget (hm : x.height ≤ m) (hl : l ≤ h) (hh : h-l ≤ 2^m)
    (hs : x.ends ≤ s) (hs' : 0 < s) (hq : s ≤ 2^m) (d c : ℕ) :
    let b := m - Nat.log 2 s
    (Description.bits m (x.output l h).length b d + x.walkCount l h * (c*(d+1)))^3 ≤
      (64 * (38+c) * (d+1)) ^ 3 * s * (2^m)^2 := by
  obtain ⟨hb, hb'⟩ := ratio_index hs' hq
  exact budget d c hb' (x.length_le hm hl hs hs' hb) _ (x.walks_le hm hl hh hs hs' hb)

/-- Descriptors, bin choices and bounded-length walk encodings fit in
a single message. The bit string for the walks may include arbitrary
subsets of tests and their answers within the specified per-walk bound. -/
theorem encoded_budget {D d : ℕ} (hm : x.height ≤ m) (hl : l ≤ h) (hh : h-l ≤ 2^m)
    (hs : x.ends ≤ s) (hv : s ≤ (x.output l h).length)
    (hs' : 0 < s) (hq : s ≤ 2^m) (hD : 0 < D) (hd : D ≤ 2^d) (c : ℕ) :
    ∃ B, B^3 ≤ (64 * (38+c) * (d+1)) ^ 3 * s * (2^m)^2 ∧
      Nonempty ((Description m (x.output l h).length D ×
        (Fin (x.walkCount l h * (c*(d+1))) → Bool)) ↪ (Fin B → Bool)) := by
  let b := m - Nat.log 2 s
  let v := (x.output l h).length
  let w := x.walkCount l h * (c*(d+1))
  have hb : 2^m ≤ v * 2^b :=
    (ratio_index hs' hq).1.trans (Nat.mul_le_mul_right _ hv)
  obtain ⟨f⟩ := Description.encoding (hs'.trans_le hv) hD hb hd
  refine ⟨Description.bits m v b d + w, x.total_budget hm hl hh hs hs' hq d c, ?_⟩
  let g : (Description m v D × (Fin w → Bool)) ↪
      ((Fin (Description.bits m v b d) → Bool) × (Fin w → Bool)) :=
    Function.Embedding.prodMap f (Function.Embedding.refl _)
  have he : Fintype.card ((Fin (Description.bits m v b d) → Bool) × (Fin w → Bool)) ≤
      Fintype.card (Fin (Description.bits m v b d + w) → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, pow_add, le_refl]
  exact ⟨g.trans (Function.Embedding.nonempty_of_card_le he).some⟩

end Requests
end IntervalSums.Anchor.Search
