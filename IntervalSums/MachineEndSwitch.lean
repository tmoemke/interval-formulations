/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetBranches

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Changing the order when few anchors occur at each height -/
namespace IntervalSums.Machine.GramLP.Endpoint
open Lower Upper Signed.Gram Signed.Gram.Parameters
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


/-- If the two orders differ by at most one, the ordinary construction
already has the desired rate. If the smaller order is large, the capped
bound pays for it as well. -/
def change (p : Power) (n K : ℕ) (Q : ℚ) : Bool :=
  if Parameters.useLocal p K Q then decide (order p K Q + 1 < order p n Q) else false

variable (p : Power) (n K : ℕ) {Q : ℚ}

theorem order_two : 2 ≤ order p K Q := le_max_left ..

def temporary (p : Power) (K : ℕ) (Q : ℚ) : Power :=
  .finite (order p K Q) (by exact_mod_cast (order_two (Q := Q) p K : 1 < order p K Q))

theorem gap (h : change p n K Q = true) :
    Parameters.useLocal p K Q = true ∧ order p K Q + 1 < order p n Q := by
  simpa [change] using h

theorem limit (h : change p n K Q = true) :
    Enumerate.dyadic (1+K/Q) ≤ order p K Q ∧
    order p K Q + 1 < Enumerate.dyadic (1+n/Q) := by
  have g := (gap p n K h).2
  cases p <;> simp only [order] at * <;> omega

theorem separated (h : change p n K Q = true) :
    K/Q ≤ (2:ℚ)^(order p K Q) ∧ (2:ℚ)^(order p K Q) < n/Q := by
  have e := limit p n K h
  have le : ∀ (x : ℚ) (b : ℕ), Enumerate.dyadic x ≤ b ↔ x ≤ (2:ℚ)^b := by
    intro x b
    rw [Enumerate.dyadic, Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
    simp
  have u := (le _ _).mp e.1
  have v := lt_of_not_ge (mt (le _ _).mpr (not_le_of_gt e.2))
  rw [pow_succ] at v
  constructor
  · linarith
  linarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := order p K Q)]

theorem order_change (h : change p n K Q = true) :
    order (temporary p K Q) n Q = order p K Q := by
  have he := (limit p n K h).2
  have ho := order_two (Q := Q) p K
  change max 2 (min ⌈(order p K Q : ℚ)⌉₊ (Enumerate.dyadic (1+n/Q))) = _
  rw [Nat.ceil_natCast]
  omega

theorem flags (h : change p n K Q = true) :
    Parameters.useLocal (temporary p K Q) n Q = true ∧ Parameters.useMass (temporary p K Q) n Q = true := by
  rw [Parameters.useLocal,Parameters.useMass,order_change p n K h]
  exact ⟨(gap p n K h).1,decide_eq_true (separated p n K h).2⟩

theorem cover_anchors (hQ : 1 ≤ Q) (h : change p n K Q = true) :
    (K:ℝ)/(2:ℝ)^(depth 17 Q) ≤ 2^(order p K Q) := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have he : (K:ℝ)/(Q:ℝ) ≤ 2^(order p K Q) := by exact_mod_cast (separated p n K h).1
  rw [depth_eq 17 (zero_lt_one.trans_le hQ)]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg K) (zero_lt_one.trans_le hq)
    (cover 17 hq)).trans he

theorem change_pt {ι : Type} {R n K : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    (h : PT R x (fun i => (p i).input)) (hK : PT R x (fun i => field (K i))) :
    PT R x (fun i => [change (p i).power (n i) (K i) (1/(p i).ε)]) := by
  have m := order_pt (p := fun i => (p i).power) h.left hK (inverse h)
  have f := local_pt (p := fun i => (p i).power) h.left hK (inverse h)
  have g := (m.countNat.addNat (b := fun _ => 1) (PT.const h.input _)).ltNat
    (localOrder h).countNat
  exact (f.ite g (PT.const h.input [false])).eq (fun i => by
    unfold change
    split <;> rfl)

end
end IntervalSums.Machine.GramLP.Endpoint
