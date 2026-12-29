/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleRank
public import IntervalSums.MachineSingleSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Checking a leaf name from the recorded boundary counts -/
namespace IntervalSums.Machine.Single.Names
open Words.Dimensions Words.Threshold Comparison.Pivot.Band
open Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n a D d f k l r : ι → ℕ} {x : ι → Tape}
    {S : ι → Finset ℚ} {w : ι → ℚ} {c : ι → Rational.Cell}
    {e : (i : ι) → LeafName (n i) (D i) (f i)}
    {j : (i : ι) → Fin (perfect (a i)).size}
    {v : (i : ι) → Rational.Guess (n i) (S i)}

theorem aligned_pt {s : ι → Finset ℕ}
    (hf : PT R x (fun i => ticks (f i))) (hD : PT R x (fun i => ticks (D i)))
    (hk : PT R x (fun i => ticks (k i))) (he : PT R x (fun i => Physical.leaf (e i)))
    (hs : PT R x (fun i => ticks (s i).card)) (ht : PT R x (fun i => ticks (first (s i)))) :
    TestsPT R x (fun i => aligned (f i) (D i) (k i) (e i).path (s i)
      (e i).fine (e i).first (e i).n) := by
  unfold Physical.leaf at he
  have cmp := (hs.countNat.decNatLe (Cells.four_pt hD.countNat)).decAnd
    (he.left.bitRows.size.countNat.ltNat (succ hf).countNat)
  have fine (b : Bool) := (he.right.right.right.same (PT.const he.input [b])).eq
    (z := fun i => [decide ((e i).fine = b)]) (by intro i; simp; cases (e i).fine <;> cases b <;> rfl)
  have l := he.right.left.countNat
  have m := he.right.right.left.countNat
  have yes := (fine true).decAnd ((l.decNatEq ht.countNat).decAnd (m.decNatEq hs.countNat))
  have no := (fine false).decAnd ((l.decNatEq hk.countNat).decAnd
    (m.decNatEq (PT.const he.input (field 1))))
  apply (cmp.ite yes.truth no.truth).eq
  intro i
  by_cases h : (s i).card ≤ D i^4 ∧ (e i).path.length < f i+1 <;> simp only
    [aligned,decide_eq_true_eq,h,and_self,if_true,if_false]

theorem check_pt
    {e : (i : ι) → LeafName (perfect (a i)).size (D i) (f i)}
    {v : (i : ι) → Rational.Guess (perfect (a i)).size (S i)}
    (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hS : PT R x (fun i => table ratField ((S i).sort (· ≤ ·))))
    (hv : PT R x (fun i => Catalog.sorted (v i))) (hi : PT R x (fun i => ticks (j i).val))
    (he : PT R x (fun i => Physical.leaf (e i))) (hpow : Bound R (fun i => 2^a i))
    (hb : Bound R (fun i => 2^(f i+1))) :
    TestsPT R x (fun i => check (v i) (a i) (D i) (2^f i) (c i) (j i) (e i)) := by
  have hk := rank_pt ha hi hpow
  have h := path_bound e hb
  have hp := he
  unfold Physical.leaf at hp
  have p := hp.left.bitRows
  have u := Cells.follow_pt hc p h
  have t := Cells.follow_pt hc (Cells.parent_pt p) (h.mono (by
    intro i
    exact Nat.pow_le_pow_right (by decide) (by rw [List.length_dropLast]; omega)))

  obtain ⟨hl,ht,hmem⟩ := readCell_pt hS hv u hk
  have hr := (readCell_pt hS hv t hk).1
  have valid := Cells.valid_pt hD.countNat ha (Cells.two_pt hf) hl hr p u t
  exact hmem.truth.andBit (valid.truth.andBit (aligned_pt hf hD hk he hl ht))

end IntervalSums.Machine.Single.Names
