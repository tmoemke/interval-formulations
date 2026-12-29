/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonCode
public import IntervalSums.GramReadyProbe
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prime selection and the inner loop of a prefix probe

A bounded scan with trial division produces the very prime used in a
comparison seed. A single pass computing consecutive powers suffices to
hash a prefix. Both costs are charged even for an inconsistent record.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Finset Comparison Enumerate

variable {U W d p : ℕ}

def trial (n : ℕ) := decide (2 ≤ n ∧ ∀ k ∈ range n, k ∣ n → k = 1)

theorem trial_eq (n : ℕ) : trial n = true ↔ Nat.Prime n := by
  simp only [trial,decide_eq_true_eq,mem_range,Nat.prime_def_lt]

def sieve (U : ℕ) :=
  (range (8192*U+1)).filter fun n => 4096*U < n ∧ trial n = true

def select (U : ℕ) : ℕ × ℕ :=
  (if h : (sieve U).Nonempty then (sieve U).min' h else 0,
    ∑ n ∈ range (8192*U+1), (n+1))

theorem select_eq (hU : 0 < U) : (select U).1 = Comparison.prime U hU := by
  have hp := prime_spec hU
  have hm : Comparison.prime U hU ∈ sieve U :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hp.2.2),hp.2.1,(trial_eq _).mpr hp.1⟩
  have hn : (sieve U).Nonempty := ⟨_,hm⟩
  simp only [select,dif_pos hn]
  refine Nat.le_antisymm (min'_le _ _ hm) ?_
  obtain ⟨hm,hk,ht⟩ := mem_filter.mp (min'_mem _ hn)
  exact Nat.find_min' (prime_exists hU)
    ⟨(trial_eq _).mp ht,hk,Nat.le_of_lt_succ (mem_range.mp hm)⟩

theorem select_ops (U : ℕ) : (select U).2 ≤ (8192*U+1)^2 := by
  have h := sum_le_card_nsmul (range (8192*U+1)) (fun n => n+1) (8192*U+1)
    (fun _ hm => mem_range.mp hm)
  rw [card_range,smul_eq_mul,← pow_two] at h
  exact h

def foldPrefix (y : Number d) (z : ZMod p) : ℕ → ZMod p × ZMod p × ℕ
  | 0 => (0,1,0)
  | e+1 =>
      let v := foldPrefix y z e
      (v.1 + (if bit y e then v.2.1 else 0),v.2.1 * z,v.2.2+4)

theorem foldPrefix_spec (y : Number d) (z : ZMod p) (e : ℕ) :
    foldPrefix y z e = (Comparison.value y e z,z^e,4*e) := by
  induction e with
  | zero => simp [foldPrefix,Comparison.value]
  | succ e ih =>
    simp only [foldPrefix,ih,Comparison.value,sum_range_succ,pow_succ,Nat.mul_succ]

def answer (t : Tape p (steps U)) (y : Number d) : Probe (steps U) → Reply × ℕ
  | .inl (i,_,e) =>
    let v := foldPrefix y (t i).1 e
    (residue ((t i).2 * v.1),v.2.2 + 2)
  | .inr e => (if bit y e then 1 else 0,1)

theorem answer_eq (t : Tape p (steps U)) (y : Number d) (q : Probe (steps U)) :
    (answer t y q).1 = truthful t y q := by
  rcases q with ⟨i,j,e⟩|e <;> simp only [answer,foldPrefix_spec,truthful,probe]

def fuel (W : ℕ) := (8192*W+8)^2

theorem answer_ops (t : Tape p (steps U)) (y : Number d) (q : Probe (steps U))
    (hq : Comparison.index q ≤ 2*U) (hu : U ≤ W) :
    (select U).2 + (answer t y q).2 ≤ fuel W := by
  have hp : (answer t y q).2 ≤ 8*U+2 := by
    rcases q with ⟨i,j,e⟩|e <;> simp only [answer,foldPrefix_spec,Comparison.index] at * <;> omega
  apply (Nat.add_le_add (select_ops U) hp).trans
  exact le_trans (b := fuel U) (by unfold fuel; nlinarith) (by unfold fuel; gcongr)

theorem fuel_le {B : ℕ} (hB : 1024 ≤ B) (hW : Within B W 65) :
    Within B (fuel W) 140 := by
  have ha := Within.one (show 8 ≤ B by omega)
  have hc : Within B 8192 2 := (by decide : 8192 ≤ 1024^2).trans (Nat.pow_le_pow_left hB _)
  exact Within.raise (by omega) (((hc.mul hW).add (by omega) ha).pow 2) (by decide)

theorem script_probe {r : ℕ} (x : Upper.Uniform.Script U r) (hu : 1 < U)
    (l : Fin (Nat.clog 2 (r+1))) (j : Slot (steps U)) (q : Probe (steps U)) (y : Reply)
    (h : (x l).val j = some (q,y)) : Comparison.index q ≤ 2*U := by
  have hx := (x l).property
  simp only [requests, Finset.mem_image] at hx
  obtain ⟨w,_,hw⟩ := hx
  rw [← hw] at h
  exact (enumeration hu).2 w j q y h

end IntervalSums.Signed.Gram.ReaderCost
