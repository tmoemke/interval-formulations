/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rank continuations inside one target

At the node of height h the cut's rank modulo 2^h selects one of the
remaining labels. The stored turn suffix supplies the higher bits.
Outside that physical interval the curve is extended monotonically
by clamping. Those additional values require no constraints.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical PatternRoles
noncomputable section

variable {q l n M H k t : ℕ} {S A I Z : Type}

def bucket (q h r : ℕ) := q * (r % 2^h) / 2^h

theorem bucket_lt (hM : 0 < M) (h r : ℕ) : bucket M h r < M :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt r (Nat.two_pow_pos h)) hM)

theorem bucket_read (q h r : ℕ) :
    Full.read h q r = (Full.origin h r : ℝ) + (bucket q h r : ℝ) * (2:ℝ)^h / q := by
  rw [Full.read,bucket,Nat.mod_eq_sub_mul_div,Nat.mul_comm (2^h)]
  rfl

theorem bucket_split (hq : 2^t ∣ q) (hk : t ≤ k) (h r : ℕ) :
    bucket q (h+t) r = offset q t (Turns.memory k (r / 2^h)) +
      bucket (q / 2^t) h r := by
  have he : r % (2^h * 2^t) = r % 2^h + 2^h * (r / 2^h % 2^t) := by
    have hu := Nat.mod_add_div (r % (2^h * 2^t)) (2^h)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hu
    exact hu.symm
  have hf : q * (r % 2^h + 2^h * (r / 2^h % 2^t)) =
      (q / 2^t * (r % 2^h)) * 2^t + ((r / 2^h % 2^t) * (q / 2^t)) * (2^h * 2^t) := by
    conv => lhs; lhs; rw [← Nat.div_mul_cancel hq]
    ring
  rw [offset,Turns.suffix hk,bucket,bucket,pow_add,he,hf,
    Nat.add_mul_div_right _ _ (by positivity),Nat.mul_div_mul_right _ _ (by positivity),add_comm]

def rankCurve (R : RankData n H) (h i : ℕ) (hM : 0 < M) : Curve n M :=
  ⟨fun a => ⟨min (M * (R.r a - i * 2^h) / 2^h) (M-1),
    (min_le_right _ _).trans_lt (by omega)⟩,
    fun _ _ hab => Fin.mk_le_mk.mpr (min_le_min (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (R.mono hab) _))) le_rfl)⟩

theorem rankCurve_at (R : RankData n H) (h i : ℕ) (hM : 0 < M) (a : Fin (n+1))
    (ha : R.r a / 2^h = i) :
    ((rankCurve R h i hM).val a).val = bucket M h (R.r a) := by
  subst i
  have he : R.r a - R.r a / 2^h * 2^h = R.r a % 2^h := by
    rw [Nat.mod_eq_sub_mul_div,mul_comm (2^h)]
  simp only [rankCurve,he]
  exact min_eq_left (Nat.le_sub_one_of_lt (bucket_lt hM h _))

theorem rankCurve_offset (R : RankData n H) (h i : ℕ) (hq : 2^t ∣ q)
    (hk : t ≤ k) (hm : 0 < q / 2^t) (a : Fin (n+1)) (ha : R.r a / 2^h = i) :
    offset q t (Turns.memory k i) + ((rankCurve R h i hm).val a).val =
      bucket q (h+t) (R.r a) := by
  rw [rankCurve_at R h i hm a ha,bucket_split hq hk,ha]

/-- At height zero a single physical rank suffices, even if the
target resolution exceeds the width of the block. -/
theorem rankCurve_zero (R : RankData n H) (i : ℕ) (hM : 0 < M) (a : Fin (n+1))
    (ha : R.r a = i) : ((rankCurve R 0 i hM).val a).val = 0 := by
  rw [rankCurve_at R 0 i hM a (by simpa using ha)]
  simp [bucket,Nat.mod_one]

theorem rankCurve_descend (R : RankData n H) (h i : ℕ) (b : Bool)
    (hq : 2^(t+1) ∣ q) (hm : 0 < q / 2^t) (hm' : 0 < q / 2^(t+1))
    (a : Fin (n+1)) (ha : R.r a / 2^h = 2*i+b.toNat) :
    ((rankCurve R (h+1) i hm).val a).val = b.toNat * (q / 2^(t+1)) +
      ((rankCurve R h (2*i+b.toNat) hm').val a).val := by
  have ha' : R.r a / 2^(h+1) = i := by
    rw [pow_succ,← Nat.div_div_eq_div_mul,ha]
    cases b <;> simp
    omega
  have hc := rankCurve_offset R h _ hq (le_refl (t+1)) hm' a ha
  have hp := rankCurve_offset R (h+1) i (dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ t)) hq)
    (Nat.le_succ t) hm a ha'
  rw [← Turns.descend_eq,offset_descend hq le_rfl,Nat.add_assoc] at hc
  rw [show h+1+t = h+(t+1) by omega] at hp
  exact Nat.add_left_cancel (hp.trans hc.symm)

theorem eval_rankCurve (P : Instance n A S I Z) (L : Levels I H) (weight : Z → ℝ)
    (p : Pattern) (R : RankData n H) (h i : ℕ) (hq : 2^t ∣ q) (hk : t ≤ k)
    (hm : 0 < q / 2^t) (x : Record Z q l) (ha : R.r (pos P x) / 2^h = i) :
    eval P L weight p (offset q t (Turns.memory k i)) (rankCurve R h i hm) x =
      band P L weight p (bucket q (h+t) (R.r (pos P x))) x := by
  rw [eval,readLabel,rankCurve_offset R h i hq hk hm _ ha]

end
end IntervalSums.Upper.NamedKey.GridFit.Target
