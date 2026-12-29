/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed solver costs including the length of the actual input tape

The structural size charges the positions through the slot count, and
includes the dimension and query count. Binary data are charged by their
encoded length. The separated estimate allows an arbitrarily large bit
length without raising it to a dimension-dependent power.
-/

namespace IntervalSums.Machine.Dyadic
open CutSize SumProgram Multitape

def structuralSize (u m d : Nat) := u+m+d+2
def solverSize (x : Tape) (u m d : Nat) := x.length + structuralSize u m d
def solverBudget (x : Tape) (u m d : Nat) (ε : Rat) :=
  graphResource (solverSize x u m d) u m d ε

variable {ι : Type} {x y : ι → Tape} {u m d : ι → Nat} {ε : ι → Rat}

theorem budgetSize (x : ι → Tape) (u m d : ι → Nat) (ε : ι → Rat) :
    Bound (fun i => solverBudget (x i) (u i) (m i) (d i) (ε i))
      (fun i => solverSize (x i) (u i) (m i) (d i)) :=
  (Bound.base _).mono (fun _ => Nat.le_add_right _ _)

theorem budgetShort (x : ι → Tape) (u m d : ι → Nat) (ε : ι → Rat) :
    Short (fun i => solverBudget (x i) (u i) (m i) (d i) (ε i)) x :=
  (budgetSize x u m d ε).mono (fun _ => Nat.le_add_right _ _)

theorem budgetSlots (x : ι → Tape) (u m d : ι → Nat) (ε : ι → Rat) :
    Bound (fun i => solverBudget (x i) (u i) (m i) (d i) (ε i)) u :=
  (budgetSize x u m d ε).mono (fun _ => by unfold solverSize structuralSize; omega)

theorem budgetCount (x : ι → Tape) (u m d : ι → Nat) (ε : ι → Rat) :
    Bound (fun i => solverBudget (x i) (u i) (m i) (d i) (ε i))
      (fun i => ((u i + 1)*2^signedWidth (m i) (d i) (u i) (ε i))^(d i)) :=
  (Bound.base _).mono (fun _ => Nat.le_add_left _ _)

theorem budgetList (x : ι → Tape) (u m d : ι → Nat) (ε : ι → Rat)
    (hd : ∀ i, 1 ≤ d i) :
    Bound (fun i => solverBudget (x i) (u i) (m i) (d i) (ε i))
      (fun i => 2^signedWidth (m i) (d i) (u i) (ε i)) :=
  (Bound.base _).mono (fun i => candidate_le (hd i))

/-- Uniform program and degree, with the combined input-size convention. -/
theorem solverTapes (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (h : PT (fun i => solverBudget (x i) (u i) (m i) (d i) (ε i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let T := (solverSize (x i) (u i) (m i) (d i):ℝ) ^ (k * rate (d i) (ε i))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ q, tm.Halts j src (setup (q,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  apply graphTapes (N := fun i => solverSize (x i) (u i) (m i) (d i))
    (u := u) (m := m) _ _ _ hd he h1 h
  all_goals intro i; simp only [solverSize,structuralSize]; omega

theorem separated_power_le (x : Tape) (u m d : Nat) (ε : Rat)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) (k : Nat) :
    (((solverBudget x u m d ε + 2)^k : Nat) : ℝ) ≤
      ((x.length : ℝ)+1)^k * (structuralSize u m d:ℝ) ^ ((6673*k:Nat) * rate d ε) := by
  let s := structuralSize u m d
  let a := graphResource s u m d ε + 2
  have ha : solverBudget x u m d ε + 2 = x.length + a := by
    unfold solverBudget solverSize a graphResource s
    omega
  have hx : x.length + a ≤ (x.length+1)*a := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by unfold a; omega)) _
  have hs := graph_power_le (N := s) (u := u) (m := m) (by unfold s structuralSize; omega)
    (by unfold s structuralSize; omega) (by unfold s structuralSize; omega) hd he h1 k
  rw [ha]
  refine (Nat.cast_le.mpr (Nat.pow_le_pow_left hx k)).trans ?_
  rw [Nat.mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The bit length also admits a fixed polynomial factor, independent
of both the accuracy and the dimension. -/
theorem separatedTapes (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (h : PT (fun i => solverBudget (x i) (u i) (m i) (d i) (ε i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let T := ((x i).length+1:ℝ)^k *
        (structuralSize (u i) (m i) (d i):ℝ) ^ ((6673*k:Nat) * rate (d i) (ε i))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ q, tm.Halts j src (setup (q,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  obtain ⟨p,k,hp⟩ := h.tapes
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨j,hj,q,hq,hs⟩ := hp i
  have ht := separated_power_le (x i) (u i) (m i) (d i) (ε i) (hd i) (he i) (h1 i) k
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,q,hq,fun a ha b hb => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs a ha b hb)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end IntervalSums.Machine.Dyadic
