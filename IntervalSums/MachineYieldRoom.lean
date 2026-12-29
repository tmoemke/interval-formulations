/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldBuckets
public import IntervalSums.MachinePhysicalRoom
public import IntervalSums.MachineLPSlot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Bounds for the maximum resolution at each distance -/
namespace IntervalSums.Machine.Yield
open Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
open GramLP Single Comparison.Pivot.Band
noncomputable section

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

variable {ι : Type} {R n m M : ι → ℕ} {x : ι → Tape}
    {d : (i : ι) → Fin (Full.cap (m i))} {small : Bool}

structure Room (R m M : ι → ℕ) (small : Bool) : Prop where
  full : Bound R (fun i => 2^(2^m i))
  seeds : Bound R (fun i => (physical (m i) (M i)).count)
  envelope : Bound R (fun i => 2^(∑ j : Source (m i), envelopeAt (M i) j))
  raw : small = false → ∀ {κ : Type} (ix : κ → ι) (d : (i : κ) → Fin (Full.cap (m (ix i)))),
    Bound (R ∘ ix) (fun i => 2^Anchor.localBits (D (M (ix i)) (d i).val))

theorem Room.pull {κ : Type} (h : Room R m M small) (ix : κ → ι) :
    Room (R ∘ ix) (m ∘ ix) (M ∘ ix) small :=
  ⟨h.full.pull ix,h.seeds.pull ix,h.envelope.pull ix,fun e _ j => h.raw e (ix ∘ j)⟩

theorem Room.make {N u : ι → ℕ} {Q : ι → ℝ} (hb : Bound R (fun i => 2^u i))
    (hr : ∀ i, Candidates.Room (n i) (m i) (M i) (N i) (Q i) (u i) small) :
    Room R m M small :=
  ⟨hb.mono fun i => Nat.pow_le_pow_right (by decide) (hr i).grid,
    hb.mono fun i => (Listing.count_nat _).trans_le (hr i).seed,
    hb.mono fun i => Nat.pow_le_pow_right (by decide) (hr i).envelope,
    fun e _ ix d => (hb.pull ix).mono fun i =>
      Nat.pow_le_pow_right (by decide) ((hr (ix i)).raw e (d i))⟩

theorem Room.top (h : Room R m M small) (d : (i : ι) → Fin (Full.cap (m i))) :
    Physical.Room R (fun i => m i - (d i).val/2) (fun i => D (M i) (d i).val)
      (fun i => 2^(m i-(d i).val/2)) (fun _ => 0) (fun i => U (M i) (d i).val) := by
  refine ⟨h.full.mono (fun _ => Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))),h.envelope.mono ?_⟩
  intro i
  have he : envelopeAt (M i) (Origin.top (d i)) ≤
      ∑ j : Source (m i), envelopeAt (M i) j :=
    Finset.single_le_sum (f := envelopeAt (M i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (Origin.top (d i)))
  have heq : (Origin.topRow (d i)).envelope (M i) (d i).val = envelopeAt (M i) (Origin.top (d i)) := rfl
  rw [← heq] at he
  have ht : (Origin.topRow (d i)).excess = 0 := by
    change m i - (d i).val / 2 - Nat.log 2 (2^(m i - (d i).val/2)) = 0
    rw [Nat.log_pow (by decide : 1 < 2),Nat.sub_self]
  unfold Allocation.envelope Allocation.pivots Allocation.walks at he
  rw [ht] at he
  exact Nat.pow_le_pow_right (by decide) he

theorem Room.depth (h : Room R m M small) : Bound R (fun i => 2^m i) :=
  h.full.mono fun _ => Nat.lt_two_pow_self.le

theorem Room.gen (h : Room R m M small) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) :
    PT R x (fun i => table (physical (m i) (M i)).code (physical (m i) (M i)).input.data) :=
  (genPhysical hm hM).build h.seeds

theorem atSeed {s : (i : ι) → PhysicalSeeds (m i) (M i)}
    (hs : PT R x (fun i => (physical (m i) (M i)).code (s i)))
    (hd : PT R x (fun i => ticks (d i).val)) :
    PT R x (fun i => (GramLP.seeds (U (M i) (d i).val) (pos_U (M i) (d i).val)).code (s i (d i))) := by
  change PT R x (fun i => table (fun j : Fin (Full.cap (m i)) => (GramLP.seeds (U (M i) j.val) (pos_U (M i) j.val)).code (s i j))
    (List.finRange (Full.cap (m i)))) at hs
  exact hs.nth (v := d) hd (by intro i; simp)

end
end IntervalSums.Machine.Yield
