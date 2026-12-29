/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateIndexBits
public import IntervalSums.RationalSlotCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Integer fields, shifts and rank tests for arbitrary candidate tags

Neither a claimed mark nor a supplied bit of the path is assumed
honest. Each bound follows from the indicated finite types.
-/
namespace IntervalSums.Enumerate
open Protocol Packets

variable {b n m k e d H : ℕ}

theorem row_fields (hk : k < Full.cap m) (i : ℕ) (u : Row m k i)
    (j : Fin (len m k i)) :
    len m k i ≤ 2^m+1 ∧ (u.val j).val < 2^(resolutionBits m+1) := by
  refine ⟨(Nat.succ_le_succ (Nat.div_le_self _ _)).trans (Local.marks_le _ _),?_⟩
  apply (u.val j).isLt.trans_le
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (precision_le hk)

theorem tag_fields (hn : n ≤ 2^b) (u : Tag n m) (bit : Bool)
    (k : Fin (Full.cap m)) (d : Fin (2*Full.cap m)) :
    2*u.2.2.val + bit.toNat < 2^(2*Full.cap m+1) ∧
    ∀ s j, u.2.1 k d = some (s,j) → s.val < b+4 := by
  refine ⟨?_,fun s _ _ => s.isLt.trans_le (digits_le hn)⟩
  rw [pow_succ']
  have : bit.toNat ≤ 1 := by cases bit <;> decide
  have := u.2.2.isLt
  omega

theorem mask_fields (u : Fin (2^Full.cap m)) (he : e ≤ H+1)
    (hk : k ≤ Full.cap m) (dir : Bool) :
    let r := u.val * 2^e
    r < 2^indexBits H m ∧
    r / 2^e % 2^k < 2^indexBits H m ∧
    Shift.mask dir k < 2^indexBits H m := by
  intro r
  have hm {a : ℕ} (ha : a ≤ H + 4*(2*(m+1))+4) : 2^a ≤ 2^indexBits H m :=
    Nat.pow_le_pow_right (by decide) ha
  unfold Full.cap at hk
  have hs := hm (a:=k) (by omega)
  refine ⟨?_,(Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le hs,?_⟩
  · have hl := Nat.mul_lt_mul_of_pos_right u.isLt (Nat.two_pow_pos e)
    rw [← pow_add] at hl
    exact hl.trans_le (hm (by unfold Full.cap; omega))
  · apply lt_of_lt_of_le _ hs
    have := Nat.two_pow_pos k
    unfold Shift.mask
    split <;> omega

theorem node_position {l j u a z fuel : ℕ} (hl : l ≤ n+1) (hj : j ≤ n+1) (hu : u ≤ n+1) :
    (Marks.Tree.node j .gap .gap).locate fuel (e+1) l u a z ≤ n+1 := by
  cases fuel <;> simp only [Marks.Tree.locate]
  all_goals split_ifs <;> omega

namespace Local
variable {S A I Z : Type} [Fintype Z] {P : Instance n A S I Z}
    {L : Levels I H} {w : Z → ℝ} (D : PriceData P L w)

theorem query_fields (u : Tag n m) (l : ℕ) (p : Fin 96) (i : Fin 3)
    (he : e ≤ H+1) (hl : live m e k d) :
    IndexWithin (indexBits H m) e (Full.resolution m k) (query D u e l k d p i) := by
  rw [query_eq,← D.coords.request_eq]
  exact (D.coords.request_index u l p i he hl).1

theorem child_fields (u v : Tag n m) (l j : ℕ) (p : Fin 96) (i : Fin 3)
    (he : e ≤ H) (hl : live m (e+1) k d) (bit : ℕ) (hb : bit ≤ 1) :
    let g := query D u (e+1) l k d p i
    IndexWithin (indexBits H m) e (Full.resolution m k) (g.down e bit) ∧
    (0 < g.fuel → IndexWithin (indexBits H m) e (Full.resolution m k)
      (query D v e j k (d+1) p i)) := by
  intro g
  refine ⟨(query_fields D u l p i (Nat.succ_le_succ he) hl).down hb,?_⟩
  intro hf
  change 0 < k+(m-k/2)-d at hf
  exact query_fields D v j p i (by omega) ⟨hl.1,by have := hl.2.1; omega,by omega⟩

end Local
end IntervalSums.Enumerate
