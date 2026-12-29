/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateShape
public import IntervalSums.EnumerateRows
public import IntervalSums.SparseAllocation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating walk allocations by sorted names and unary lengths

The proposal records at most v active pivots and at most R walk
markers. Extra names have length zero. This avoids an unrestricted
function enumeration over all pivots.
-/
namespace IntervalSums.Enumerate.Walks
open Finset Anchor Comparison.Batch.Budget

variable {P R v b : ℕ}

def write : {n : ℕ} → (Fin n → ℕ) → List Bool → List Bool
  | 0, _, w => w
  | _+1, l, w => Shape.unary (l 0) (write (Fin.tail l) w)

def read : (n : ℕ) → List Bool → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n+1, w =>
    match Shape.readUnary w with
    | none => fun _ => 0
    | some (j,u) => Fin.cons j (read n u)

theorem read_write {n : ℕ} (l : Fin n → ℕ) (w : List Bool) :
    read n (write l w) = l := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [write,read,Shape.readUnary_emit]
    simp only [ih,Fin.cons_self_tail]

theorem write_length {n : ℕ} (l : Fin n → ℕ) (w : List Bool) :
    (write l w).length = n + (∑ i, l i) + w.length := by
  induction n with
  | zero => simp [write]
  | succ n ih =>
    rw [write,Shape.unary_size,ih,Fin.sum_univ_succ]
    simp only [Fin.tail_def]
    omega

theorem read_complete {n : ℕ} (l : Fin n → ℕ) (h : ∑ i, l i ≤ R) :
    ∃ t : Fin (n+R) → Bool, read n (List.ofFn t) = l := by
  let w := List.replicate (R - ∑ i, l i) false
  let v := write l w
  have he : v.length = n + R := by
    simp only [v,w,write_length,List.length_replicate]
    omega
  suffices hh : ∃ t : Fin (n+R) → Bool, List.ofFn t = v by
    obtain ⟨t,ht⟩ := hh
    exact ⟨t,by rw [ht]; exact read_write l w⟩
  generalize n+R = k at he ⊢
  subst k
  exact ⟨v.get,List.ofFn_get _⟩

abbrev Code (P R v : ℕ) :=
  ListCode.Lists (min P v) P × (Fin (min P v + R) → Bool)

def decode (P R v : ℕ) (w : Code P R v) : Fin P → ℕ :=
  let l := read (min P v) (List.ofFn w.2)
  fun i => ∑ j, if w.1.val j = i then l j else 0

theorem complete {l : Fin P → ℕ} (h : l ∈ sparseShapes P R v) :
    ∃ w : Code P R v, decode P R v w = l := by
  obtain ⟨hr,hs⟩ := mem_sparseShapes.mp h
  let s := univ.filter (fun i => 0 < l i)
  have hc : s.card ≤ P := by simpa using card_le_univ s
  obtain ⟨t,ht,_,he⟩ := exists_subsuperset_card_eq (subset_univ s) (le_min hc hs) (by simp)
  let e := t.orderEmbOfFin he
  have hm : ∑ j, l (e j) ≤ R := by
    rw [← sum_image (f := l) (g := e) e.injective.injOn]
    exact (sum_le_sum_of_subset (subset_univ _)).trans hr
  obtain ⟨z,hz⟩ := read_complete _ hm
  refine ⟨(⟨e,e.monotone⟩,z),funext fun i => ?_⟩
  simp only [decode,hz]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    simp [e.injective.eq_iff]
  have hl : l i = 0 := by
    by_contra! hne
    apply hi
    rw [show Set.range e = ↑t from range_orderEmbOfFin _ _]
    exact ht (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hne⟩)
  rw [hl]
  exact sum_eq_zero fun j _ => if_neg (fun h => hi ⟨j,h⟩)


def codes (P R v : ℕ) : Enumeration (Code P R v) :=
  (rows P (min P v)).prod
    (Enumeration.pi fun _ : Fin (min P v + R) => Enumeration.bools)

theorem code_count (R : ℕ) (hp : P ≤ v*2^b) :
    (codes P R v).entries.length ≤ 2^(v*(b+3)+R) := by
  rw [Enumeration.length]
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ (ListCode.card_le (min P v) hp)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left b (min_le_right P v)
  rw [Nat.mul_add,Nat.mul_comm v b]
  omega

def shapes (P R v : ℕ) : Finset (Fin P → ℕ) :=
  (((codes P R v).entries.map (decode P R v)).toFinset).filter
    (fun l => (∑ i, l i) ≤ R ∧ (univ.filter fun i => 0 < l i).card ≤ v)

theorem shapes_eq (P R v : ℕ) : shapes P R v = sparseShapes P R v := by
  ext l
  rw [shapes,mem_filter]
  constructor
  · exact fun h => mem_sparseShapes.mpr h.2
  intro h
  obtain ⟨w,hw⟩ := complete h
  exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,(codes P R v).listed w,hw⟩),
    mem_sparseShapes.mp h⟩

end IntervalSums.Enumerate.Walks
