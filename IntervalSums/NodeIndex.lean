/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recover a node's rank index at its physical endpoint

This identifies the parent of an occupied rank node without retaining
an absolute rank in the ordinary state.
-/
namespace IntervalSums.RankData.Cuts.Realized
noncomputable section

variable {n H m u u' : ℕ} {C C' : Cuts} (r : Realized n H m u C)
    (r' : Realized n H m u' C')

theorem read (t : Fin (n+1)) (hl : C.lo ≤ t.val) (hr : t.val < C.hi) :
    r.X.index u t = r.x := by
  rw [r.cuts.left] at hl
  rw [r.cuts.right] at hr
  exact (r.X.mem_block r.occ t).mp ⟨hl,Nat.le_of_lt_succ hr⟩

include r in
theorem nonempty : C.lo < C.hi := by
  rw [r.cuts.left,r.cuts.right]
  exact Nat.lt_succ_of_le (r.X.block u r.x).nonempty

theorem parent (hX : r'.X = r.X) (hu : u' = u+1) (hl : C'.lo ≤ C.lo) (hr : C.hi ≤ C'.hi) :
    r'.x = r.x / 2 := by
  have hn : C.lo ≤ n := by
    rw [r.cuts.left]
    exact (r.X.block u r.x).nonempty.trans (r.X.block_hi _ _)
  let t : Fin (n+1) := ⟨C.lo,Nat.lt_succ_of_le hn⟩
  have he := r'.read t hl (r.nonempty.trans_le hr)
  subst u'
  rw [hX,RankData.index_add,pow_one,r.read t le_rfl r.nonempty] at he
  exact he.symm

end
end IntervalSums.RankData.Cuts.Realized
