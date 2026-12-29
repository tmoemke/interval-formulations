/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateDataBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Separating correctness from the time allowance

For a fixed rational input, some bit bound always exists. At any fixed
argument width the score oracle is queried on a finite set. The maximum
output width on this set suffices for correctness, without any restriction
on its growth as a function of the input length.
-/
namespace IntervalSums.Enumerate

private theorem finite_arguments (b : ℕ) : Finite {x : ℚ // Bits b x} := by
  let code : {x : ℚ // Bits b x} → Bool × Fin (2^b) × Fin (2^b) :=
    fun x => (decide (0 ≤ x.val.num), ⟨_,x.property.lt.1⟩, ⟨_,x.property.lt.2⟩)
  apply Finite.of_injective code
  intro x y he
  obtain ⟨hs,hn,hd⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have hn' : x.val.num.natAbs = y.val.num.natAbs := congrArg Fin.val hn
  have hd' : x.val.den = y.val.den := congrArg Fin.val hd
  have hs' : 0 ≤ x.val.num ↔ 0 ≤ y.val.num := by
    apply Iff.of_eq
    simpa only [decide_eq_true_eq] using congrArg (· = true) hs
  have he' : x.val.num = y.val.num := by omega
  apply Subtype.ext
  exact (Rat.num_div_den _).symm.trans (by rw [he',hd',Rat.num_div_den])

private theorem finite_width {J : Type} [Fintype J] (f : J → ℚ) :
    ∃ b, ∀ j, Bits b (f j) := by
  let size := fun j => (f j).num.natAbs + (f j).den
  let b := ∑ j, size j
  refine ⟨b+1,fun j => Bits.of_lt ?_ ?_⟩
  · have h : size j ≤ b := Finset.single_le_sum (f := size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact (Nat.le_add_right _ _).trans_lt (h.trans_lt Nat.lt_two_pow_self)
  · have h : size j ≤ b := Finset.single_le_sum (f := size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact (Nat.le_add_left _ _).trans_lt (h.trans_lt Nat.lt_two_pow_self)

namespace Data
variable {n : ℕ} {S A I Z : Type} {P : Instance n A S I Z} (d : Data P)

theorem size_exists [Fintype A] [Fintype I] (ε : ℚ) : ∃ b, d.Size ε b := by
  obtain ⟨b,hb⟩ := finite_width (fun _ : Unit => ε)
  obtain ⟨c,hc⟩ := finite_width d.scale
  obtain ⟨e,he⟩ := finite_width (fun j : Fin n × A => d.contribution j.1 j.2)
  exact ⟨n+b+c+e,(by omega : n ≤ n+b+c+e).trans Nat.lt_two_pow_self.le,
    (hb ()).mono (by omega),fun i => (hc i).mono (by omega),
    fun i a => (he (i,a)).mono (by omega)⟩

theorem oracle_exists [Fintype Z] (b i : ℕ) : ∃ c, d.Oracle b c i := by
  let X := {x : ℚ // Bits (scoreBits b i) x}
  letI : Finite X := finite_arguments _
  letI : Fintype X := Fintype.ofFinite X
  obtain ⟨c,hc⟩ := finite_width (fun a : Z × X × X => d.score a.1 a.2.1.val a.2.2.val)
  exact ⟨c,fun z x y hx hy _ _ => hc (z,⟨x,hx⟩,⟨y,hy⟩)⟩

end Data
end IntervalSums.Enumerate
