/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Anchor
public import IntervalSums.PerfectPivots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common subdivision witness for an actual rank block

Retain the two recursive derivations. The path data and the final cells
of the block description then come from the same trees, even at tied
thresholds or when one of the roots receives no marks.
-/
namespace IntervalSums.Anchor.Subdivision
open Classical Finset Comparison.Pivot.Band
noncomputable section

structure Witness (z : ℕ → ℝ) (D a L f n : ℕ) (g : ℝ) (c : Cell) where
  l : Shape
  r : Shape
  b : ℕ → Cell
  e : ℕ → Cell
  hl : Builds z D a L g 0 f (Lset (range n) z c) (left c) l b
  hr : Builds z D a L g 0 f (Rset (range n) z c) (right c) r e
  inside : ∀ i < n, c.Contains (z i)
  width : c.width = 2^(f+1)
  scale : g = 2^f

namespace Witness
variable {z : ℕ → ℝ} {D a L f n : ℕ} {g : ℝ} {c : Cell} (W : Witness z D a L f n g c)

include W

theorem half : (left c).width = 2^f := by
  simp [left,W.width,pow_succ]

theorem root_scale : g = (left c).width * 2^0 := by
  rw [W.half,pow_zero,mul_one,W.scale]

theorem left_rule : Shape.Allowed a D 0 W.l := W.hl.allowed W.half W.root_scale

theorem right_rule : Shape.Allowed a D 0 W.r := W.hr.allowed W.half W.root_scale

theorem count : W.l.marks + W.r.marks = n := by
  rw [W.hl.marks,W.hr.marks]
  exact (card_filter_add_card_filter_not _).trans (card_range _)

theorem valid (hL : ((D : ℝ)^4)^D ≤ (2 : ℝ)^L) :
    Valid z D a g (range n) c (merge z c W.b W.e) := by
  refine valid_fork (W.hl.valid ?_ W.half W.root_scale hL)
    (W.hr.valid ?_ W.half W.root_scale hL)
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact ⟨(W.inside i (mem_range.mp h)).1,h'⟩
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    refine ⟨le_of_not_gt h',?_⟩
    simp only [right]
    linarith [(W.inside i (mem_range.mp h)).2]

end Witness

def coords (B : Marks.Block) (a : ℕ) (T : ℕ → ℝ) (i : ℕ) :=
  T (B.mark (2^a) (i+1))

theorem coords_mono (B : Marks.Block) (a : ℕ) {T : ℕ → ℝ} (ht : Separated T) :
    Monotone (coords B a T) :=
  fun _ _ h => ht.strict.monotone (B.mark_mono (Nat.two_pow_pos _) (Nat.succ_le_succ h))

theorem actual (B : Marks.Block) (a D f : ℕ) (T : ℕ → ℝ) (ht : Separated T)
    (hz : 0 ≤ T B.lo) (hg : T (B.hi+1) - T B.lo ≤ (2 : ℝ)^f) :
    ∃ c : Cell, Nonempty (Witness (coords B a T) D a (localBits D) f (perfect a).size (2^f) c) := by
  let c : Cell := ⟨Grid.origin (2^f) (T B.lo),2^(f+1),by positivity⟩
  have hw : (left c).width = 2^f := by simp [left,c,pow_succ]
  let z := coords B a T
  let s := range (perfect a).size
  obtain ⟨l,b,hl⟩ := build z D a (localBits D) 0 (2^f) (Lset s z c) (left c) hw
  obtain ⟨r,e,hr⟩ := build z D a (localBits D) 0 (2^f) (Rset s z c) (right c) hw
  refine ⟨c,⟨⟨l,r,b,e,hl,hr,?_,rfl,rfl⟩⟩⟩
  intro i _
  obtain ⟨h₁,h₂⟩ := Grid.origin_bounds hz (by positivity : 0 < (2 : ℝ)^f)
  obtain ⟨ha,hb⟩ := B.mark_bounds (2^a) (i+1)
  refine ⟨h₁.trans (ht.strict.monotone ha),?_⟩
  simp only [coords,c,pow_succ]
  linarith [ht.strict.monotone hb]

/-- Forget the recursive proofs, retaining exactly their shapes and merged cells. -/
def Witness.toBlockDescription {B : Marks.Block} {a D f : ℕ} {T : ℕ → ℝ} {c : Cell}
    (W : Witness (coords B a T) D a (localBits D) f (perfect a).size (2^f) c) :
    BlockDescription B a D T (2^f) := by
  have hv := W.valid (localBits_cover D)
  refine ⟨W.l,W.r,W.count.trans (perfect_size a),W.left_rule,W.right_rule,
    merge (coords B a T) c W.b W.e,?_,?_,?_⟩
  · simpa only [perfect_size,coords] using hv.placed
  · simpa only [perfect_size] using hv.apart
  · simpa only [perfect_size,Nat.cast_pow,Nat.cast_ofNat] using hv.final

end
end IntervalSums.Anchor.Subdivision
