/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramAllocation
public import IntervalSums.MachineForestTrees

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Per-source search bounds including the auxiliary tree list -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R a D d f s b U : ι → ℕ} {x : ι → Machine.Tape}
    {c : ι → Slice.Rational.Cell}

structure Room (R a D s b U : ι → ℕ) : Prop where
  full : Bound R (fun i => 2^(2^a i))
  charge : Bound R (fun i => 2^(Anchor.Description.bits (a i) (picks (s i) (b i)) (b i)
    (Nat.clog 2 (D i)) + walks (s i) (b i) * (36 * steps (U i) + 11)))

theorem Room.pull {κ : Type} (h : Room R a D s b U) (ix : κ → ι) :
    Room (R ∘ ix) (a ∘ ix) (D ∘ ix) (s ∘ ix) (b ∘ ix) (U ∘ ix) :=
  ⟨h.full.pull ix,h.charge.pull ix⟩

theorem Room.vis (h : Room R a D s b U) :
    Bound R (fun i => 2^(walks (s i) (b i)*(36 * steps (U i) + 11))) :=
  h.charge.mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

theorem Room.des (h : Room R a D s b U) :
    Bound R (fun i => 2^(Anchor.Description.bits (a i) (picks (s i) (b i)) (b i)
      (Nat.clog 2 (D i)))) :=
  h.charge.mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem Room.walk (h : Room R a D s b U) :
    Bound R (fun i => 2^(walks (s i) (b i))) :=
  h.vis.mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega))

theorem Room.pivots (h : Room R a D s b U) :
    Bound R (fun i => 2^a i) := h.full.mono fun _ => Nat.lt_two_pow_self.le

def maxTree (a s b : ℕ) := 24*2^a + 40*walks s b + 4

theorem Room.forest (h : Room R a D s b U) :
    Bound R (fun i => 2^maxTree (a i) (s i) (b i)) := by
  apply (((h.full.pow 24).mul (h.walk.pow 40)).mul (Bound.const R (2^4))).mono
  intro i
  rw [maxTree,pow_add,pow_add,mul_comm 24,mul_comm 40,pow_mul,pow_mul]

theorem maxTree_size {a s b : ℕ} :
    Anchor.Description.lengthBound a (picks s b) b ≤ maxTree a s b := by
  have he : Nat.sqrt (2^a * picks s b) ≤ 2^a + picks s b :=
    (Nat.sqrt_le_sqrt (show 2^a * picks s b ≤ (2^a + picks s b) * (2^a + picks s b) from
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))).trans_eq (Nat.sqrt_eq _)
  have he' : picks s b ≤ walks s b :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hw : picks s b * (b+2) = walks s b := by rw [picks,walks,mul_assoc,pow_two]
  rw [Anchor.Description.lengthBound,Anchor.nodeBound,maxTree,hw]
  omega

open Words.Dimensions

theorem picks_pt (hs : PT R x (fun i => ticks (s i))) (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ticks (picks (s i) (b i))) :=
  tick_mul hs (tick_add hb (b := fun _ => 2) (PT.const hs.input _))

theorem walks_pt (hs : PT R x (fun i => ticks (s i))) (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ticks (walks (s i) (b i))) :=
  tick_mul hs (GramLP.pow_ticks 2 (tick_add hb (b := fun _ => 2) (PT.const hs.input _)))

theorem Room.trees (h : Room R a D s b U) (ha : PT R x (fun i => ticks (a i)))
    (hs : PT R x (fun i => ticks (s i))) (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ticks (maxTree (a i) (s i) (b i))) :=
  tick_add (tick_add (tick_mul (a := fun _ => 24) (PT.const hs.input _) (ha.powTwo.ticksNat h.pivots))
    (tick_mul (a := fun _ => 40) (PT.const hs.input _) (walks_pt hs hb)))
    (b := fun _ => 4) (PT.const hs.input _)

end
end IntervalSums.Machine.Physical
