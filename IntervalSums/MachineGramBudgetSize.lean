/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetTime
public import IntervalSums.MachineGramRequest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Bounding the scalar LP parameters by the original tape -/

namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper

variable {ι : Type} {n N R f : ι → ℕ} {p : ι → Power} {ε : ι → ℚ}

theorem bCandidates (C : ℕ) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hN : Bound R N)
    (hf : ∀ i, (f i:ℝ) ≤ Candidates.bound (p i).real (n i) (N i) (1/(ε i:ℝ)) C) :
    Bound R f := by
  apply ((hu.pow C).mul (hN.pow C)).mono
  intro i
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  apply (hf i).trans
  unfold Candidates.bound
  rw [mul_comm (C:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (expansion_bounds (n i) (p i) (he i) (h1 i)).1 C)
    (by positivity)

theorem bTime (C : ℕ) (hn : ∀ i, 2 ≤ n i) (hnN : ∀ i, n i ≤ N i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hN : Bound R N) :
    Bound R (fun i => Time.B (n i) (N i) (ε i) (p i).real C) :=
  bCandidates (Time.D C) he h1 hu hN fun i =>
    Time.B_le (p i).real C (hn i) (hnN i) (by exact_mod_cast he i) (by exact_mod_cast h1 i)

namespace InputSize

variable {x y : Tape} {d : ℕ}

theorem fst (h : (Frame.encode x y).length ≤ d) : x.length ≤ d := by
  rw [Frame.length_encode] at h
  omega

theorem snd (h : (Frame.encode x y).length ≤ d) : y.length ≤ d := by
  rw [Frame.length_encode] at h
  omega

theorem items {A : Type} {e : A → Tape} {l : List A} (h : (table e l).length ≤ d) :
    l.length ≤ d := by
  have hh := rows_length (l.map e)
  rw [List.length_map] at hh
  exact hh.trans h

theorem card {A : Type} [Fintype A] {e : A → Tape} (s : Enumerate.Input A)
    (h : (table e s.data).length ≤ d) : Fintype.card A ≤ d := by
  rw [← s.read.length]
  exact items h

theorem entry {A : Type} {e : A → Tape} {l : List A} (h : (table e l).length ≤ d) {v : A}
    (hv : v ∈ l) : (e v).length ≤ d := (entry_length e hv).trans h

end InputSize

namespace Request
open InputSize
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n)

noncomputable def L := p.input.length+2

theorem size_input : p.input.length ≤ p.L := Nat.le_add_right _ _

theorem size_base : p.base.input.length ≤ p.L := snd (snd p.size_input)

theorem size_n : n ≤ p.L := by
  have h := items (fst (snd (snd (snd p.size_base))))
  rwa [List.length_finRange] at h

theorem size_power : ReaderCost.PowerBits p.L p.power := by
  have h : (ratField (exponent p.power)).length ≤ p.L := fst p.size_input
  cases hq : p.power with
  | one | infty => trivial
  | finite u hu =>
    rw [hq] at h
    exact (bits_of_length u).mono h

theorem size_mass (i : I) : Enumerate.Bits p.L (p.d.mass i) :=
  (bits_of_length _).mono (fst (entry (fst (snd p.size_input)) (p.qs.complete i)))

theorem size_code (z : Z) : (p.code z).length ≤ p.L :=
  entry (snd (snd (snd (snd (snd (snd p.size_base)))))) (p.zs.complete z)

theorem size_data : p.d.toData.Size p.ε p.L := by
  refine ⟨p.size_n.trans Nat.lt_two_pow_self.le,
    (bits_of_length _).mono (fst (snd p.size_base)),fun i => ?_,fun j a => ?_⟩
  · have h := fst (snd (snd (snd (snd p.size_base))))
    exact (bits_of_length _).mono (snd (entry h (p.qs.complete i)))
  have h := entry (fst (snd (snd (snd p.size_base)))) (List.mem_finRange j)
  exact (bits_of_length _).mono (fst (snd (entry h (p.aa.complete a))))

theorem size_S [Fintype S] : Fintype.card S ≤ p.L :=
  InputSize.card p.ss (fst (fst (snd (snd p.size_base))))

theorem size_A [Fintype A] : Fintype.card A ≤ p.L :=
  InputSize.card p.aa (fst (snd (fst (snd (snd p.size_base)))))

theorem size_I [Fintype I] : Fintype.card I ≤ p.L :=
  InputSize.card p.qs (fst (snd p.size_input))

theorem size_Z [Fintype Z] : Fintype.card Z ≤ p.L :=
  InputSize.card p.zs (snd (snd (snd (snd (snd (snd p.size_base))))))

end Request
end IntervalSums.Machine.GramLP
