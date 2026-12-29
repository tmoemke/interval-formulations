/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPartition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reindexing all payments across an edge

Every continued parent role corresponds to exactly one positive-depth
child role. The identity concerns arbitrary real scores, including
negative ones. No unused role may be omitted by a one-sided estimate.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Reserved
open Classical Finset GridFit
noncomputable section

variable {m : ℕ} {k k' : Distance m} {h h' : ℕ}

theorem sum_successors (ha : Agrees k' k h') (he : h = h'+1)
    (f : Reserved k' h' → ℝ) :
    (∑ j : Reserved k' h', if 0 < j.val.1.val then f j else 0) =
      ∑ r : Reserved k h, if hr : r.val.1.val < common k h r.val then
        f ⟨(r.next hr).val,r.next_active hr ha he⟩ else 0 := by
  let i := reservedChild ha he
  let z := fun r : Reserved k h => if hr : r.val.1.val < common k h r.val then
    f ⟨(r.next hr).val,r.next_active hr ha he⟩ else 0
  let u := reservedSource k' h'
  calc
    _ = ∑ j ∈ univ.map u, if 0 < j.val.1.val then f j else 0 := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro r _ hr
      exact if_neg fun hp => hr (mem_map.mpr ⟨⟨⟨r.val,hp⟩,r.property⟩,mem_univ _,rfl⟩)
    _ = ∑ r ∈ univ.map i, z r := by
      rw [sum_map,sum_map]
      refine sum_congr rfl fun j _ => ?_
      have hm : (i j).val.1.val < common k h (i j).val := by
        change (parent j.val).1.val < common k h (parent j.val)
        rw [he]
        exact (active_parent ha j.val j.property).2
      unfold z
      rw [if_pos (show 0 < (u j).val.1.val from j.val.property),dif_pos hm]
      exact congrArg f (Subtype.ext (congrArg (fun z : Linked m => z.val)
        (parent_injective (show parent j.val = parent ((i j).next hm) from rfl))))
    _ = ∑ r, z r := by
      refine sum_subset (subset_univ _) ?_
      intro r _ hr
      unfold z
      exact dif_neg fun hp =>
        hr (mem_map.mpr ⟨⟨r.next hp,r.next_active hp ha he⟩,mem_univ _,rfl⟩)

end
end IntervalSums.Upper.NamedKey.PatternRoles.Reserved
