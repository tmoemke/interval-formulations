/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketArmRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact extreme occupancy from truncated boundary ranks

Any positive digit precision preserves comparisons against powers
of two. Thus the two truncated gap values of an occupied child
determine, at every lower level, whether its leftmost and rightmost
geometric descendants are occupied.
-/
namespace IntervalSums

theorem Truncation.tau_lt_pow {D : ℕ} (hD : 0 < D) (v h : ℕ) :
    tau D v < 2^h ↔ v < 2^h := by
  refine ⟨fun ht => ?_,fun hv => (tau_le _ _).trans_lt hv⟩
  by_contra! hle
  have hv := (Nat.two_pow_pos h).trans_le hle
  have hg := Nat.le_log_of_pow_le (by decide) hle
  have hs : shift D v ≤ Nat.log 2 v := by unfold shift; omega
  have hw : 2^(Nat.log 2 v - shift D v) ≤ v / 2^shift D v := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel hs]
    exact Nat.pow_log_le_self _ hv.ne'
  have he := Nat.mul_le_mul_right (2^shift D v) hw
  rw [← pow_add,Nat.sub_add_cancel hs] at he
  exact ht.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hg).trans he)

namespace RankData
open Finset Truncation
variable {n H h t j l u D m : ℕ} {R : RankData n H} {T : Marks.Tree}

namespace Canonical

theorem first_occupied (hc : R.Canonical T (h+t) j l u) (hne : l < u)
    (hD : 0 < D) :
    j * 2^t ∈ R.occupied h ↔ (distances D T (h+t) l u).1 < 2^h := by
  rw [distances_eq hD hc.valid hne]
  dsimp only
  rw [tau_lt_pow hD]
  let a : Fin (n+1) := ⟨l,hne.trans_le hc.upper⟩
  have ha := (hc.valid.bounds.2 l le_rfl hne).1
  have he : j * 2^(h+t) = (j * 2^t) * 2^h := by rw [pow_add]; ring
  have hr : R.rankFn l = R.r a := R.rankFn_at a
  rw [he,hr] at ha ⊢
  constructor
  · intro hm
    obtain ⟨b,_,hb⟩ := mem_image.mp hm
    have hu : R.index (h+t) b = j := by
      rw [R.index_add,hb,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have hl := R.mono (show a ≤ b from ((hc.fibre b).mp hu).1)
    have hh := Nat.lt_div_mul_add (a := R.r b) (Nat.two_pow_pos h)
    change R.r b < R.index h b * 2^h + 2^h at hh
    rw [hb] at hh
    omega
  · intro hl
    exact mem_image.mpr ⟨a,mem_univ _,Nat.div_eq_of_lt_le ha (by rw [Nat.succ_mul]; omega)⟩

theorem last_occupied (hc : R.Canonical T (h+t) j l u) (hne : l < u)
    (hD : 0 < D) :
    (j+1) * 2^t - 1 ∈ R.occupied h ↔ (distances D T (h+t) l u).2 < 2^h := by
  rw [distances_eq hD hc.valid hne]
  dsimp only
  rw [tau_lt_pow hD]
  let a : Fin (n+1) := ⟨u-1,by have := hc.upper; omega⟩
  have ha := (hc.valid.bounds.2 (u-1) (by omega) (by omega)).2
  have he : j * 2^(h+t) + 2^(h+t) = ((j+1) * 2^t) * 2^h := by rw [pow_add]; ring
  have hr : R.rankFn (u-1) = R.r a := R.rankFn_at a
  rw [he,hr] at ha ⊢
  have ht := Nat.two_pow_pos t
  have he' : (j+1)*2^t-1 = j*2^t+(2^t-1) := by rw [Nat.succ_mul]; omega
  have hj : (j+1)*2^t-1+1 = (j+1)*2^t := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) ht)
  have he'' := congrArg (· * 2^h) hj
  rw [Nat.succ_mul (_ - 1) _] at he''
  constructor
  · intro hm
    obtain ⟨b,_,hb⟩ := mem_image.mp hm
    have hu : R.index (h+t) b = j := by
      rw [R.index_add,hb,he',Nat.add_comm,Nat.add_mul_div_right _ _ ht,
        Nat.div_eq_of_lt (by omega : 2^t-1 < 2^t),Nat.zero_add]
    have hl := R.mono (show b ≤ a from Nat.le_sub_one_of_lt ((hc.fibre b).mp hu).2)
    have hh : R.index h b * 2^h ≤ R.r b := Nat.div_mul_le_self _ _
    rw [hb] at hh
    have := Nat.two_pow_pos h
    omega
  · intro hl
    refine mem_image.mpr ⟨a,mem_univ _,Nat.div_eq_of_lt_le ?_ ?_⟩
    · change ((j+1) * 2^t-1) * 2^h ≤ R.r a
      omega
    · rw [hj]
      exact ha

end Canonical

/-- The two extreme descendants at the split both exist. -/
def Cross (R : RankData n H) (h t j : ℕ) :=
  (2*j+1) * 2^t - 1 ∈ R.occupied h ∧ (2*j+1) * 2^t ∈ R.occupied h

theorem cross_children (hc : R.Cross h t j) :
    2*j ∈ R.occupied (h+t) ∧ 2*j+1 ∈ R.occupied (h+t) := by
  have ht := Nat.two_pow_pos t
  have hl := R.ancestor_mem hc.1 t
  have hr := R.ancestor_mem hc.2 t
  rw [show (2*j+1)*2^t-1 = 2*j*2^t+(2^t-1) by rw [Nat.succ_mul]; omega,
    Nat.add_comm (2*j*2^t),Nat.add_mul_div_right _ _ ht,
    Nat.div_eq_of_lt (by omega : 2^t-1 < 2^t),Nat.zero_add] at hl
  rw [Nat.mul_div_cancel _ ht] at hr
  exact ⟨hl,hr⟩

theorem Arm.cross {u : ℕ} (a : R.Arm m u j)
    (ht : a.t = t+1) (hm : a.t = a.k.val) : R.Cross a.h t j := by
  obtain ⟨hl,hr⟩ := a.meeting_node hm
  rw [ht] at hl hr
  obtain ⟨hl,hr⟩ := meeting_children (a.separate t (by omega)) hl hr
  have he : a.i+1 = (2*j+1) * 2^t := by
    have hu := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mp (hl.trans_lt (Nat.lt_succ_self _))
    change a.i < (2*j+1) * 2^t at hu
    have hv := (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mp hr.ge
    omega
  unfold Cross
  rw [← he,Nat.add_sub_cancel]
  exact ⟨a.left_mem,a.right_mem⟩

theorem Cross.arm {u : ℕ} (hc : R.Cross h t j) (hu : h+(t+1) = u)
    (k : Fin (Full.cap m)) (hk : k.val = t+1) (r b : Bool) :
    ∃ a : R.Arm m u j, a.k = k ∧ a.t = k.val ∧ a.right = r ∧ a.sourceRight = b := by
  let i := (2*j+1)*2^t-1
  have ht := Nat.two_pow_pos t
  have hj : i+1 = (2*j+1)*2^t := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) ht)
  have hl : i / 2^t = 2*j := by
    rw [show i = 2*j*2^t+(2^t-1) by unfold i; rw [Nat.succ_mul]; omega,
      Nat.add_comm,Nat.add_mul_div_right _ _ ht,
      Nat.div_eq_of_lt (by omega : 2^t-1 < 2^t),Nat.zero_add]
  have hr : (i+1) / 2^t = 2*j+1 := by rw [hj,Nat.mul_div_cancel _ ht]
  have hs : ∀ s, s < k.val → i / 2^s ≠ (i+1) / 2^s := by
    intro s he ha
    have hb := congrArg (· / 2^(t-s)) ha
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,
      Nat.add_sub_of_le (by omega : s ≤ t),hl,hr] at hb
    omega
  have hm : i / 2^k.val = j ∧ (i+1) / 2^k.val = j := by
    rw [hk,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,hl,hr]
    omega
  exact ⟨⟨h,i,k,k.val,r,b,hc.1,hj.symm ▸ hc.2,by rw [hk,hu],le_rfl,hs,
    hm.1.trans hm.2.symm, by rw [hm.1,hm.2,ite_self]⟩,rfl,rfl,rfl,rfl⟩

end RankData
end IntervalSums
