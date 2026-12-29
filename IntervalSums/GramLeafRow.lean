/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafName
public import IntervalSums.GramLeafCounts
public import IntervalSums.IndexedRows
public import IntervalSums.PhysicalRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decomposition of a truthful physical row

The descriptor tests depend only on a short monotone list of counts.
Checking this list and all the answers factors over individual marks.
-/
namespace IntervalSums.Anchor.Subdivision.Slice
open Classical Finset Comparison.Pivot Comparison.Pivot.Band
noncomputable section

abbrev Row (a D d f : ℕ) (c : Cell) (s b U : ℕ) :=
  Σ K : {K : Finset (Fin (perfect a).size) // K.card ≤ s},
    (Witness.header a D d f c).Data a (x := perfect a) K.val ×
    ↥(visible (perfect a) s b U K.val)

namespace Row

variable {a D d f s b U : ℕ} {hU : 0 < U} {c : Cell} {g : ℝ} {z : ℕ → ℝ}
    (u : Row a D d f c s b U) (t : Comparison.Seed U hU)

def sites : Finset ℝ :=
  univ.biUnion (fun i =>
    let p := (u.2.1.val i).path
    edges (follow c p) ∪ edges (follow c p.dropLast))

theorem sites_bound : u.sites.card ≤ 4*((perfect a).kept u.1.val).card := by
  have he (v : Cell) : (edges v).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ 4 (fun i _ => (card_union_le _ _).trans
    (Nat.add_le_add (he _) (he _)))).trans ?_
  simp [mul_comm]

def supports (g : ℝ) (v : Guess (perfect a).size u.sites) : Prop :=
  ∀ i, Checks a D g c (readCell v) i.val (u.2.1.val i)

def replies (j : ℕ) (w : ℝ) : Prop :=
  ∀ i : (perfect a).kept u.1.val, (perfect a).orderAt 0 i.val = j →
    ∀ l, l.1.1 = i.val → ∀ q y, u.2.2.val l = some (q,y) →
    let e := u.2.1.val i
    y = Comparison.truthful t (raw (follow c e.path) (e.bits d) d w) q

variable (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)

theorem supports_iff :
    u.supports g (counts (perfect a).size z u.sites) ↔
      (W.honest hz s).holds u.1.val u.2.1 () := by
  rw [Honest.holds_iff _ u.1.property,Subtype.ext_iff,funext_iff]
  apply forall_congr'
  intro i
  change _ ↔ W.leaf hz i.val = u.2.1.val i
  rw [leaf_iff W hz]
  have he :
      edges (follow c (u.2.1.val i).path) ∪ edges (follow c (u.2.1.val i).path.dropLast)
        ⊆ u.sites :=
    subset_biUnion_of_mem (fun j => edges (follow c (u.2.1.val j).path) ∪
      edges (follow c (u.2.1.val j).path.dropLast)) (mem_univ i)
  exact checks_congr (readCell_counts _ hz (union_subset_iff.mp he).1)
    (readCell_counts _ hz (union_subset_iff.mp he).2)

theorem accepts_iff :
    Honest.accepts (Honest.responses (perfect a) s b t (fun _ => W.value hz))
      ((W.honest hz s).holds u.1.val u.2.1) u.2.2.val () ↔
      u.supports g (counts (perfect a).size z u.sites) ∧
        ∀ j < (perfect a).size, u.replies t j (z j) := by
  rw [supports_iff u W hz,Honest.accepts]
  refine and_congr_right (fun hs => ?_)
  rw [Honest.holds_iff _ u.1.property,Subtype.ext_iff,funext_iff] at hs
  have he (i : (perfect a).kept u.1.val) : W.leaf hz i.val = u.2.1.val i := hs i
  constructor
  · intro h j hj i hi l hl q y hy
    subst j
    have hh := h l q y hy
    dsimp only [Honest.responses,Witness.value] at hh
    rwa [hl,he i] at hh
  intro h l q y hy
  have hk : l ∈ viewSlots (perfect a) s b U u.1.val := by
    by_contra hn
    rw [(mem_filter.mp u.2.2.property).2 l hn] at hy
    contradiction
  let i : (perfect a).kept u.1.val := ⟨l.1.1,(mem_product.mp (mem_product.mp hk).1).1⟩
  have hh := h _ (rankEquiv (perfect a) i.val).isLt i rfl l rfl q y hy
  change y = Comparison.truthful t (W.value hz i.val) q
  rw [Witness.value,he i]
  exact hh

theorem compressed :
    Indexed.compress (W.rows hz s b t) (some u) =
      if u.supports g (counts (perfect a).size z u.sites) ∧
        (∀ j < (perfect a).size, u.replies t j (z j)) then 1 else 0 := by
  simp only [← accepts_iff u t W hz]
  exact Honest.integral (W.honest hz s) rfl
    (Honest.responses (perfect a) s b t (fun _ => W.value hz)) _ _ _

end Row
end
end IntervalSums.Anchor.Subdivision.Slice
