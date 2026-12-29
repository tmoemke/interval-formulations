/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsRank

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Continuations read from a subtree

Ignore the absolute offset when decoding the marks below a tuple.
The result is a monotone function of the physical cut even on an
arbitrary graft, and gives the low bits of the rank on an accepted tree.
-/
namespace IntervalSums.Marks.Tree

theorem decode_shift (T : Tree) (h a b t : ℕ) :
    T.decode h (a+b) t = a + T.decode h b t := by
  induction T generalizing h b with
  | gap | leaf => simp [decode]
  | node j L R hl hr =>
    cases h
    · rfl
    simp only [decode]
    split <;> simp only [add_assoc,hl,hr]

theorem decode_lt (T : Tree) (h a t : ℕ) : T.decode h a t < a + 2^h := by
  induction T generalizing h a with
  | gap | leaf => simp [decode]
  | node j L R hl hr =>
    cases h with
    | zero => simp [decode]
    | succ h =>
      rw [decode,pow_succ]
      split
      · have := hl h a
        omega
      · have := hr h (a+2^h)
        omega

theorem decode_mono (T : Tree) (h a : ℕ) : Monotone (T.decode h a) := by
  intro i j hij
  induction T generalizing h a with
  | gap | leaf => simp [decode]
  | node p L R hl hr =>
    cases h with
    | zero => simp [decode]
    | succ h =>
      rw [decode,decode]
      split_ifs
      · exact hl h a
      · have hu := L.decode_lt h a i
        have hd := R.decode_shift h (a+2^h) 0 j
        rw [add_zero] at hd
        omega
      · omega
      · exact hr h (a+2^h)

end IntervalSums.Marks.Tree

namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical PatternRoles Marks
noncomputable section

variable {q l n M H k t h i lo hi : ℕ} {S A I Z : Type}
    {T : Tree} {R : RankData n H}

/-- An admissible continuation defined on every graft, using only the
erased subtree and the local height. -/
def treeCurve (n : ℕ) (T : Tree) (h : ℕ) (hm : 0 < M) : Curve n M :=
  ⟨fun a => ⟨M * T.decode h 0 a.val / 2^h,
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr
      (Nat.mul_lt_mul_of_pos_left (by simpa using T.decode_lt h 0 a.val) hm)⟩,
    fun _ _ hab => Fin.mk_le_mk.mpr (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (T.decode_mono h 0 hab)))⟩

theorem treeCurve_at (hc : R.Canonical T h i lo hi) (hm : 0 < M)
    (a : Fin (n+1)) (ha : lo ≤ a.val ∧ a.val < hi) :
    ((treeCurve n T h hm).val a).val = bucket M h (R.r a) := by
  have he := hc.valid.decode_eq ha.1 ha.2
  rw [RankData.rankFn_at] at he
  have hd := T.decode_shift h (i * 2^h) 0 a.val
  rw [Nat.add_zero,he] at hd
  have ht : T.decode h 0 a.val < 2^h := by simpa using T.decode_lt h 0 a.val
  rw [hd,bucket,add_comm (i * 2^h),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht]
  rfl

theorem eval_treeCurve (P : Instance n A S I Z) (L : Levels I H) (weight : Z → ℝ)
    (p : Pattern) (hc : R.Canonical T h i lo hi) (hq : 2^t ∣ q) (hk : t ≤ k)
    (hm : 0 < q / 2^t) (x : Record Z q l)
    (ha : lo ≤ (pos P x).val ∧ (pos P x).val < hi) :
    eval P L weight p (offset q t (Turns.memory k i)) (treeCurve n T h hm) x =
      band P L weight p (bucket q (h+t) (R.r (pos P x))) x := by
  have hi : R.r (pos P x) / 2^h = i := (hc.fibre _).mpr ha
  rw [eval,readLabel,treeCurve_at hc hm _ ha,bucket_split hq hk,hi]

/-- Even on an arbitrary graft the continuation exactly concatenates
the two children at the split. Gap children include the unary cases. -/
theorem treeCurve_join (hq : 2^(t+1) ∣ q)
    (hm : 0 < q / 2^t) (hm' : 0 < q / 2^(t+1))
    (p : ℕ) (C : Bool → Tree) (h n : ℕ) :
    treeCurve n (.node p (C false) (C true)) (h+1) hm =
      join hq p (fun b => treeCurve n (C b) h hm') := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  let b := decide (p ≤ a.val)
  have he : if b then p ≤ a.val else a.val < p := by simp [b]
  rw [join_at hq p _ a b he]
  change q / 2^t * Tree.decode (.node p (C false) (C true)) (h+1) 0 a.val / 2^(h+1) =
    b.toNat * (q / 2^(t+1)) + q / 2^(t+1) * (C b).decode h 0 a.val / 2^h
  rw [← half_size hq,mul_assoc,pow_succ' 2 h,Nat.mul_div_mul_left _ _ (by decide),Tree.decode]
  by_cases ha : a.val < p
  · simp [b,ha,not_le.mpr ha]
  · have hd := (C true).decode_shift h (2^h) 0 a.val
    rw [add_zero] at hd
    simp only [b,decide_eq_true (not_lt.mp ha),if_neg ha,Bool.toNat_true,
      zero_add,one_mul,hd,mul_add,add_comm (_ * 2^h)]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos h),add_comm]

theorem eval_treeCurve_join (P : Instance n A S I Z) (L : Levels I H) (weight : Z → ℝ)
    (p : Pattern) (hq : 2^(t+1) ∣ q) (hk : t+1 ≤ k)
    (hm : 0 < q / 2^t) (hm' : 0 < q / 2^(t+1)) (u : Fin (2^k)) (b : Bool)
    (pivot h : ℕ) (C : Bool → Tree) (x : Record Z q l)
    (ha : if b then pivot ≤ (pos P x).val else (pos P x).val < pivot) :
    eval P L weight p (offset q t u)
        (treeCurve n (.node pivot (C false) (C true)) (h+1) hm) x =
      eval P L weight p (offset q (t+1) (Turns.descend u b))
        (treeCurve n (C b) h hm') x := by
  rw [treeCurve_join hq hm hm' pivot C h n]
  exact eval_join P L weight p hq hk u b pivot _ x ha

end
end IntervalSums.Upper.NamedKey.GridFit.Target
