/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramScripts
public import IntervalSums.MachineGramBudgetBranches

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Writing all endpoint tables from the original instance -/
namespace IntervalSums.Machine.GramLP
open Upper Upper.Uniform Listing Signed.Gram Signed.Gram.Parameters
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {ι : Type} {R n : ι → ℕ} {x : ι → Machine.Tape}
    {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}


theorem powerDepth (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε)) :
    Bound R (fun i => 2^(p i).m) :=
  hu.mono fun _ => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)

variable (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))

include hn h hu in
theorem headers_pt (hs : ∀ i, (p i).direct = true) :
    PT R x (fun i => (headers (n i) (p i).m (p i).directOrder).tape) := by
  apply genHeaders (ScalarRaw.horizon (base_pt h)) (depth_pt 17 (inverse h)) (localOrder h)
  exact (bFullKey 16 hn (fun i => (p i).he) (fun i => (p i).h1) hu
    (ScalarRaw.length (base_pt h)).count_bound hs).mono fun _ => (Listing.count_nat _).le

include hn h hu in
theorem skeletons_pt (hs : ∀ i, (p i).direct = false) :
    PT R x (fun i => (skeletons (n i) (p i).m).tape) := by
  apply genSkeletons (ScalarRaw.horizon (base_pt h)) (depth_pt 17 (inverse h))
  exact (bSkeleton 16 hn (fun i => (p i).he) (fun i => (p i).h1) hu
    (ScalarRaw.length (base_pt h)).count_bound hs).mono fun _ => (Listing.count_nat _).le

include hn h hu in
theorem scripts_pt (hs : ∀ i, (p i).direct = false) :
    PT R x (fun i => (scripts (n i) (p i).m).tape) := by
  have hm := depth_pt 17 (inverse h)
  apply genScripts hm (scale_pt (ScalarRaw.horizon (base_pt h)) hm (powerDepth hu))
  exact (bScripts 16 hn (fun i => (p i).he) (fun i => (p i).h1) hu
    (ScalarRaw.length (base_pt h)).count_bound hs).mono fun _ => (scripts_count _ _).le

end
end IntervalSums.Machine.GramLP
