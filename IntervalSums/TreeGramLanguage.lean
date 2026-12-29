/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSolveCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The finite language of a ranked flow system

These finite sets are used only in the specification of the algorithm.
The source and ordered children of an input tuple are fixed, so the
unions below count a legal labelled tree exactly once.
-/
namespace IntervalSums.Flow.TreeGram
open Finset Classical
noncomputable section
variable {S T : Type}

def extensions (X : S → Finset (Tree T)) (t : T) : Branch S → Finset (Tree T)
  | .leaf => {.leaf t}
  | .unary i => (X i).map ⟨Tree.unary t,fun _ _ h => (Tree.unary.inj h).2⟩
  | .split i j => ((X i) ×ˢ (X j)).map
      ⟨fun p => Tree.split t p.1 p.2,fun _ _ h => Prod.ext
        (Tree.split.inj h).2.1 (Tree.split.inj h).2.2⟩

theorem extensions_top {X : S → Finset (Tree T)} {t : T} {b : Branch S} {x : Tree T}
    (h : x ∈ extensions X t b) : x.top = t := by
  cases b with
  | leaf => simp only [extensions,mem_singleton] at h; rw [h]; rfl
  | unary | split => obtain ⟨_,_,rfl⟩ := mem_map.mp h; rfl

variable (G : System S T) [Fintype T] [DecidableEq S]

def forest : ℕ → S → Finset (Tree T)
  | 0, _ => ∅
  | d+1, s => (univ.filter fun t => G.src t = s).biUnion fun t =>
      extensions (forest d) t (G.kids t)

theorem mem_forest (d : ℕ) (s : S) (x : Tree T) :
    x ∈ forest G d s ↔ G.Valid s x ∧ x.depth < d := by
  induction d generalizing s x with
  | zero => simp [forest]
  | succ d ih =>
    rw [forest,mem_biUnion]
    constructor
    · rintro ⟨t,ht,hx⟩
      rw [← (mem_filter.mp ht).2]
      cases he : G.kids t with
      | leaf =>
        rw [he,extensions,mem_singleton] at hx
        rw [hx]
        exact ⟨.leaf t he,Nat.succ_pos d⟩
      | unary i =>
        rw [he,extensions] at hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
        obtain ⟨hv,hd⟩ := (ih _ _).mp hy
        exact ⟨.unary t he hv,Nat.succ_lt_succ hd⟩
      | split i j =>
        rw [he,extensions] at hx
        obtain ⟨⟨y,z⟩,hp,rfl⟩ := mem_map.mp hx
        obtain ⟨hy,hz⟩ := mem_product.mp hp
        obtain ⟨hv,hd⟩ := (ih _ _).mp hy
        obtain ⟨hw,he'⟩ := (ih _ _).mp hz
        exact ⟨.split t he hv hw,Nat.succ_lt_succ (max_lt hd he')⟩
    · rintro ⟨hv,hd⟩
      cases hv with
      | leaf t h =>
        refine ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
        simp [h,extensions]
      | @unary t i h y hy =>
        refine ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
        rw [h,extensions]
        exact mem_map.mpr ⟨y,(ih i y).mpr ⟨hy,Nat.lt_of_succ_lt_succ hd⟩,rfl⟩
      | @split t i j h y z hy hz =>
        refine ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
        rw [h,extensions]
        have hl : max y.depth z.depth < d := Nat.lt_of_succ_lt_succ hd
        exact mem_map.mpr ⟨(y,z),mem_product.mpr ⟨(ih i y).mpr ⟨hy,(max_lt_iff.mp hl).1⟩,
          (ih j z).mpr ⟨hz,(max_lt_iff.mp hl).2⟩⟩,rfl⟩

theorem forest_sum (d : ℕ) (s : S) (f : Tree T → ℚ) :
    ∑ x ∈ forest G (d+1) s, f x =
      ∑ t with G.src t = s, ∑ x ∈ extensions (forest G d) t (G.kids t), f x := by
  rw [forest]
  apply sum_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hi hj =>
    hij ((extensions_top hi).symm.trans (extensions_top hj))

variable [Fintype S] [DecidablePred G.root]

def legal : Finset (Tree T) :=
  (univ.filter G.root).biUnion (forest G (Fintype.card S))

theorem mem_legal (x : Tree T) : x ∈ legal G ↔ G.Accepted x := by
  rw [legal,mem_biUnion]
  constructor
  · rintro ⟨s,hs,h⟩
    have hv := ((mem_forest G _ _ _).mp h).1
    rw [System.Accepted,hv.top]
    exact ⟨(mem_filter.mp hs).2,hv⟩
  rintro ⟨hr,hv⟩
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,hr⟩,(mem_forest G _ _ _).mpr ⟨hv,hv.depth_lt_card⟩⟩

def acceptedFintype : Fintype {x : Tree T // G.Accepted x} :=
  Fintype.subtype (legal G) (mem_legal G)

theorem legal_sum (f : Tree T → ℚ) :
    ∑ x ∈ legal G, f x =
      ∑ s with G.root s, ∑ x ∈ forest G (Fintype.card S) s, f x := by
  apply sum_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun x hi hj => hij
    (((mem_forest G _ _ x).mp hi).1.top.symm.trans ((mem_forest G _ _ x).mp hj).1.top)

end
end IntervalSums.Flow.TreeGram
