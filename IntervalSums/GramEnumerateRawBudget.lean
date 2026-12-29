/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateLayerCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prefilter inequalities at a physical distance

The compressed variant replaces a full answer number of L bits by
an index in the coordinate table. The other costs are unchanged.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Anchor.Subdivision
  Anchor.Subdivision.Slice.Rational.Record

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {m : ℕ} (d : Fin (IntervalSums.Full.cap m)) (M L f : ℕ)
    (c : Slice.Rational.Cell)

local notation "a" => (m-d.val/2)

def proposals (t : ℕ) := jointCount a (D M d.val) f (U M d.val) t

theorem raw_candidates :
    Nat.card (Origin.RawColumns d M ⟨L,f,c.real⟩) ≤ proposals d M f (2^L) :=
  joint_le c a (D M d.val) L f (U M d.val) (2^L) (by unfold D; omega) (Nat.two_pow_pos L)

theorem compressed_candidates (n : ℕ) :
    Nat.card (Origin.SmallRaw n d M ⟨L,f,c.real⟩) ≤ proposals d M f (n+2) :=
  joint_le c a (D M d.val) L f (U M d.val) (n+2) (by unfold D; omega) (by omega)

theorem proposals_bound {l t : ℕ} (ht : t ≤ 2^l) :
    proposals d M f t ≤
      2^(6*m+4*f+2*l+12+3* ∑ i : Source m, envelopeAt M i) := by
  apply (joint_count (Origin.topRow d) M d.val f rfl ht).trans
  have hh : (Origin.topRow d).envelope M d.val = envelopeAt M (Origin.top d) := rfl
  rw [hh]
  have he : envelopeAt M (Origin.top d) ≤
      ∑ i : Source m, envelopeAt M i :=
    single_le_sum (f := envelopeAt M) (fun _ _ => Nat.zero_le _) (mem_univ (Origin.top d))
  apply Nat.pow_le_pow_right (by decide)
  omega

end IntervalSums.Signed.Gram.Raw
