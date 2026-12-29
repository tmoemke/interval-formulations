/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalarRawGraph
public import IntervalSums.CompactSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar tape resource and the reciprocal accuracy bound

The resource uses only the input length and the depth determined by
the accuracy. The width of a tag, the two precision parameters and
all preprocessing costs are polynomially bounded in that resource.
-/

namespace IntervalSums.Machine.ScalarRaw
open SumProgram Multitape

def budget (x : Tape) (ε : Rat) := x.length + 2^(2^Enumerate.depth ε)

variable {ι : Type} {R n m : ι → Nat}

set_option exponentiation.threshold 512 in
theorem bTags (hn : Bound R n) (hm : Bound R (fun i => 2^(2^m i))) :
    Bound R (fun i => Compact.tagBound (n i) (m i)) := by
  apply ((hm.pow 165388).mul ((((hn.scale 5).inc 1).scale 4).pow 512)).mono
  intro i
  simp only [Compact.tagBound,← pow_mul,Nat.mul_comm 165388]
  exact le_rfl

theorem bits_le {ε : Rat} (he : 0 < ε) : Enumerate.bits ε ≤ Enumerate.depth ε := by
  apply Nat.clog_mono_right
  apply Nat.ceil_mono
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by norm_num) he.le

theorem bShort (x : ι → Tape) (ε : ι → Rat) :
    Short (fun i => budget (x i) (ε i)) x :=
  (Bound.base _).mono (fun _ => Nat.le_add_right _ _)

theorem bExp (x : ι → Tape) (ε : ι → Rat) :
    Bound (fun i => budget (x i) (ε i)) (fun i => 2^(2^Enumerate.depth (ε i))) :=
  (Bound.base _).mono (fun _ => Nat.le_add_left _ _)

theorem bDepth (x : ι → Tape) (ε : ι → Rat) :
    Bound (fun i => budget (x i) (ε i)) (fun i => 2^Enumerate.depth (ε i)) :=
  (bExp x ε).mono (fun _ => Nat.lt_two_pow_self.le)

theorem bDigits (x : ι → Tape) (ε : ι → Rat) (he : ∀ i, 0 < ε i) :
    Bound (fun i => budget (x i) (ε i)) (fun i => 2^Enumerate.bits (ε i)) :=
  (bDepth x ε).mono (fun i => Nat.pow_le_pow_right (by decide) (bits_le (he i)))

theorem expansion_le {ε : Rat} (he : 0 < ε) (h1 : ε ≤ 1) (k : Nat) :
    (((2^(2^Enumerate.depth ε))^k:Nat):ℝ) ≤
      (2:ℝ)^(((2^20*k:Nat):ℝ)/(ε:ℝ)) := by
  rw [← pow_mul,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Enumerate.depth_eq,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Optimization.resolution_size
    (by exact_mod_cast he) (by exact_mod_cast h1)).le (Nat.cast_nonneg _)

theorem power_le (x : Tape) {ε : Rat} (he : 0 < ε) (h1 : ε ≤ 1) (k : Nat) :
    (((budget x ε + 2)^k:Nat):ℝ) ≤
      (x.length+2:ℝ)^k * (2:ℝ)^(((2^20*k:Nat):ℝ)/(ε:ℝ)) := by
  let L := 2^(2^Enumerate.depth ε)
  have hl : 2 ≤ L := by
    exact (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (show 0 < 2^Enumerate.depth ε by positivity))
  have hs : budget x ε + 2 ≤ (x.length+2)*L := by
    change x.length + L + 2 ≤ _
    rw [add_mul,two_mul]
    have := Nat.le_mul_of_pos_right x.length (show 0 < L by omega)
    omega
  apply (Nat.cast_le.mpr (Nat.pow_le_pow_left hs k)).trans
  rw [Nat.mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (expansion_le he h1 k) (by positivity)

theorem tapes {x y : ι → Tape} {ε : ι → Rat} (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (h : PT (fun i => budget (x i) (ε i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let T := ((x i).length+2:ℝ)^k * (2:ℝ)^(((2^20*k:Nat):ℝ)/(ε i:ℝ))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ q, tm.Halts j src (setup (q,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  obtain ⟨p,k,hp⟩ := h.tapes
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨j,hj,q,hq,hs⟩ := hp i
  have ht := power_le (x i) (he i) (h1 i) k
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,q,hq,fun a ha b hb => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs a ha b hb)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end IntervalSums.Machine.ScalarRaw
