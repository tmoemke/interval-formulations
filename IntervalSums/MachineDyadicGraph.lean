/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicTime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Resource for all tuples of signed counters

Unlike the preprocessing of one coordinate, the expanded graph uses
one list index and exact prefix for every coordinate simultaneously.
Its resource must grow with this Cartesian product. The graph exponent
is linear in the dimension even when that dimension is part of the input.
-/

namespace IntervalSums.Machine.Dyadic
open CutSize CutLocal Lower SumProgram Multitape

variable {ι : Type} {R u m d : ι → Nat} {ε : ι → Rat} {x : ι → Tape}

/-- Compute the number of bits for a counter list as a binary field.
This calculation does not itself enumerate the list. -/
theorem signedWidthPT (hu : PT R x (fun i => field (u i)))
    (hm : PT R x (fun i => field (m i))) (hd : PT R x (fun i => field (d i)))
    (he : PT R x (fun i => ratField (ε i))) :
    PT R x (fun i => field (signedWidth (m i) (d i) (u i) (ε i))) := by
  have two : PT R x (fun _ => field 2) := PT.const hu.input _
  have one : PT R x (fun _ => field 1) := PT.const hu.input _
  have K := he.cutResolution.powTwo
  have k := K.cutPrecision hd (he.divRat (b := fun _ => 4) (PT.const he.input _))
  have digits := ((two.mulNat k).addNat two).tickDigits.countNat
  have h := hu.tickDigits.countNat
  have r := (((two.mulNat hm).logNat).addNat h).addNat
    ((h.addNat one).mulNat (digits.addNat one))
  exact (two.mulNat K).mulNat r

def graphResource (N u m d : Nat) (ε : Rat) :=
  N + ((u+1)*2^signedWidth m d u ε)^d


theorem candidate_le {N u m d : Nat} {ε : Rat} (hd : 1 ≤ d) :
    2^signedWidth m d u ε ≤ graphResource N u m d ε := by
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_self_pow (by omega) _)

theorem graph_le {N u m d : Nat} {ε : Rat} (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) :
    ((graphResource N u m d ε + 2 : Nat):ℝ) ≤ (N:ℝ) ^ (6673 * rate d ε) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (1:ℝ) ≤ N := by linarith
  have hQ : 1 ≤ 1/(ε:ℝ) := (one_le_div (by exact_mod_cast he)).mpr (by exact_mod_cast h1)
  have he' := rate_one hd he h1
  let a := (N:ℝ) ^ (6672 * rate d ε)
  have hs : ((((u+1)*2^signedWidth m d u ε)^d:Nat):ℝ) ≤ a := by
    have hh := states (Fin d) hN hu hQ (term_one hd hQ) (signed_width hN hu hm hd he h1)
    rw [card_state,Fintype.card_fin] at hh
    apply hh.trans
    have ht := mul_le_mul_of_nonneg_left (signed_term hd hQ)
      (show 0 ≤ d*(1/(ε:ℝ)) by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold rate at he' ⊢
    linarith
  have hx : ((N+2:Nat):ℝ) ≤ a :=
    (Nat.cast_le.mpr (Nat.add_le_add_right
      (Nat.le_add_right _ (2^signedWidth m d u ε)) 2)).trans (resource_le hN hu hm hd he h1)
  unfold graphResource
  rw [Nat.add_right_comm,Nat.cast_add]
  calc
    _ ≤ 2*a := by linarith
    _ ≤ (N:ℝ)*a := mul_le_mul_of_nonneg_right hN' ((Nat.cast_nonneg _).trans hx)
    _ = (N:ℝ) ^ (6672 * rate d ε + 1) := by rw [Real.rpow_add_one (by linarith),mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)


theorem graph_power_le {N u m d : Nat} {ε : Rat} (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) (k : Nat) :
    (((graphResource N u m d ε + 2)^k : Nat):ℝ) ≤
      (N:ℝ) ^ ((6673*k:Nat) * rate d ε) := by
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (graph_le hN hu hm hd he h1) k).trans_eq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring


/-- The expanded state space is charged before the polynomial factor.
The degree is independent of the dimension. Every run prefix satisfies the displayed space
bound on the four ordinary tapes. -/
theorem graphTapes {ι : Type} {N u m d : ι → Nat} {ε : ι → Rat} {x y : ι → Tape}
    (hN : ∀ i, 2 ≤ N i) (hu : ∀ i, u i ≤ N i) (hm : ∀ i, m i ≤ N i)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (h : PT (fun i => graphResource (N i) (u i) (m i) (d i) (ε i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let T := (N i:ℝ) ^ (k * rate (d i) (ε i))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ q, tm.Halts j src (setup (q,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  obtain ⟨p,k,hp⟩ := h.tapes
  refine ⟨p,6673*k,fun i => ?_⟩
  obtain ⟨j,hj,q,hq,hs⟩ := hp i
  have ht := graph_power_le (hN i) (hu i) (hm i) (hd i) (he i) (h1 i) k
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,q,hq,fun a ha b hb => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs a ha b hb)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end IntervalSums.Machine.Dyadic
