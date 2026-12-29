/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalValid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Completeness of the descriptor generator, including empty selections -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Anchor Slice.Rational

abbrev Proposal (D s b : ℕ) := Shape × Shape × (Fin (picks s b) → Offset D)
abbrev Key (a s : ℕ) := Enumerate.Keys.Key (perfect a).size s

variable {a D d f s b : ℕ} (c : Slice.Rational.Cell) (K : Key a s)

theorem kept_le (h : 0 < s → 2^a ≤ s*2^b) : ((perfect a).kept K.val).card ≤ picks s b := by
  by_cases hs : 0 < s
  · exact (perfect a).kept_bound K.val (perfect_height a).le K.property hs (h hs)
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (K.property.trans (Nat.le_of_not_gt hs)))
  simp [Search.Requests.kept,he]

def nameData (e : Record.Data a D d f c K.val) :=
  names ((perfect a).kept K.val) e.val

theorem data_inj : Function.Injective (nameData (D := D) (d := d) (f := f) c K) :=
  fun _ _ h => Subtype.ext (names_inj _ h)

def proposals (a D s b : ℕ) (hD : 0 < D) : List (Proposal D s b) :=
  let v := Forest.trees (maxTree a s b)
  v.product (v.product (offsets D (picks s b) hD).values.entries)

def decode (d f : ℕ) (w : Proposal D s b) : Option (Record.Data a D d f c K.val) :=
  let v := Record.assign K.val f w.1 w.2.1 w.2.2
  if e : Record.valid c K.val d w.1 w.2.1 v then some (Record.make c K.val _ _ v e) else none

theorem thin_tree {t : Shape} (h : t.Pruned) (ht : t.marks = 0) : t.nodes = 0 := by
  cases t with
  | leaf => rfl
  | fork l r => exact absurd ht (Nat.ne_of_gt h.1)

theorem decode_complete (hD : 0 < D) (hb : 0 < s → 2^a ≤ s*2^b)
    (e : Record.Data a D d f c K.val) :
    ∃ w ∈ proposals a D s b hD, decode c K d f w = some e := by
  obtain ⟨x,hx⟩ := e.property.1
  have v := Record.data_valid c K.val e x hx
  have ht := kept_le K hb
  obtain ⟨o,ho⟩ := Record.assign_complete c K.val e x.left x.right v ht
  have hsize : Forest.size x.left + Forest.size x.right ≤ maxTree a s b := by
    apply le_trans _ maxTree_size
    have hu := x.marked.trans_le ht
    have hn : x.left.nodes+x.right.nodes ≤ nodeBound (2^a) (picks s b) b := by
      by_cases hs : 0 < s
      · exact Description.size_mono x ht (Nat.mul_pos hs (by omega)) hD
          ((hb hs).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))))
      have hs' : picks s b = 0 := by simp [picks,Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hs)]
      rw [thin_tree x.pruned.1 (by omega),thin_tree x.pruned.2 (by omega)]
      exact Nat.zero_le _
    unfold Forest.size Description.lengthBound
    omega
  refine ⟨(x.left,x.right,o),List.mem_product.mpr ⟨Forest.mem_trees.mpr ⟨by omega,x.pruned.1⟩,
    List.mem_product.mpr ⟨Forest.mem_trees.mpr ⟨by omega,x.pruned.2⟩,
      (offsets D (picks s b) hD).values.listed o⟩⟩,?_⟩
  simp only [decode,ho,dif_pos v]
  rfl

def descriptors (D d f b : ℕ) (hD : 0 < D) (hb : 0 < s → 2^a ≤ s*2^b) :
    Enumerate.Input (Record.Data a D d f c K.val) :=
  image (proposals a D s b hD) (decode c K d f) (decode_complete c K hD hb)

end
end IntervalSums.Machine.Physical
