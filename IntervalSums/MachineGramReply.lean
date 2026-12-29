/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramProbe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Calculating a reply to a prefix query

For each prefix position the program computes a power of the
representative of the seed in the naturals. The exponent is bounded
by the unary slot index. It reduces the sum of the selected powers
modulo the field characteristic, then reduces the residue modulo 1024.
-/
namespace IntervalSums.Machine.Probes
open Comparison Words.Dimensions
set_option maxHeartbeats 600000
variable {ι : Type} {R d j p : ι → ℕ} {x : ι → Machine.Tape}
    {y : (i : ι) → Number (d i)} {a : (i : ι) → Key (p i)}

def natural {d p : ℕ} (a : Key p) (y : Number d) (k : ℕ) :=
  if bit y k then a.1.val^k else 0

def amount {d p : ℕ} (a : Key p) (y : Number d) (j : ℕ) :=
  ∑ k ∈ Finset.range j, natural a y k

theorem amount_cast {d p : ℕ} (a : Key p) (y : Number d) (j : ℕ) [NeZero p] :
    ((amount a y j : ℕ) : ZMod p) = Comparison.value y j a.1 := by
  simp only [amount,Comparison.value,Nat.cast_sum,natural,apply_ite Nat.cast,
    Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_zero]

theorem reply_eq {d p : ℕ} (a : Key p) (y : Number d) (j : ℕ) [NeZero p] :
    (a.2.val * amount a y j) % p % 1024 = (Comparison.probe a y j).val := by
  unfold Comparison.probe residue
  change _ = (a.2 * Comparison.value y j a.1).val % 1024
  rw [← amount_cast a]
  have h : ((a.2.val * amount a y j : ℕ) : ZMod p) = a.2 * (amount a y j : ZMod p) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [← h,ZMod.val_natCast]

theorem bit_pt (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (hj : PT R x (fun i => ticks (j i))) :
    PT R x (fun i => [bit (y i) (j i)]) := by
  have k := tick_add hj (b := fun _ => 1) (PT.const hj.input _)
  have f := hy.divNat (Words.Threshold.tick_sub hd k).powTwo
  exact (f.modNat (b := fun _ => 2) (PT.const hj.input _)).decNatEq
    (m := fun _ => 1) (PT.const hj.input _)

theorem power_pt (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (hj : PT R x (fun i => ticks (j i))) (ha : PT R x (fun i => field (a i).1.val)) :
    PT R x (fun i => ratField (natural (a i) (y i) (j i))) := by
  have v := ha.natRat.powRat hj
  apply ((bit_pt hd hy hj).ite v (PT.const ha.input (ratField 0))).eq
  intro i
  cases h : bit (y i) (j i) <;> simp [natural,h]

theorem amount_pt (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (hj : PT R x (fun i => ticks (j i))) (ha : PT R x (fun i => field (a i).1.val)) :
    PT R x (fun i => field (amount (a i) (y i) (j i))) := by
  let ix := fun k : StepIndex (fun i => List.range (j i)) => k.1
  have z := (Words.Lists.range_pt hj).localInput
  have f := power_pt (a := fun k => a (ix k)) (y := fun k => y (ix k))
    (z.right.comp (hd.pull ix)) (z.right.comp (hy.pull ix)) z.left (z.right.comp (ha.pull ix))
  have g := hj.sumRange (fun i k => natural (a i) (y i) k) f
  apply g.ceilRat.eq
  intro i
  simp only [amount,← Nat.cast_sum,Nat.ceil_natCast]

theorem reply_pt (hp : ∀ i, 0 < p i) (hm : PT R x (fun i => field (p i)))
    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (hj : PT R x (fun i => ticks (j i))) (ha : PT R x (fun i => field (a i).1.val))
    (hb : PT R x (fun i => field (a i).2.val)) :
    PT R x (fun i => ticks (Comparison.probe (a i) (y i) (j i)).val) := by
  letI : ∀ i, NeZero (p i) := fun i => ⟨(hp i).ne'⟩
  have g := (hb.mulNat (amount_pt hd hy hj ha)).modNat hm
  have f := g.modNat (b := fun _ => 1024) (PT.const ha.input _)
  exact (f.eq (z := fun i => field (Comparison.probe (a i) (y i) (j i)).val)
    (fun i => by rw [reply_eq])).ticksNat
      ((Bound.const R 1024).mono (fun i => (Comparison.probe (a i) (y i) (j i)).isLt.le))

end IntervalSums.Machine.Probes
