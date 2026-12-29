/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersCover
public import IntervalSums.GramReadyClosed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Observability with the actual header and transcript automata

For a fixed rational coordinate table, all policies share the same
test family. The compressed family also accommodates every objective
and every endpoint seed. The two results apply to the main columns
alone, so no sign hypothesis on the supplemental columns is needed.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    [Fintype (Legal (base P V k))] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)
    (verify : ∀ (v : Choice P V k) (w : Key n m M), (routing P V v w).Y → Policy)
    (search : ∀ (v : Choice P V k) (_ : Key n m M),
      Reserved (distances P V m v) (level P V v) → Bool → Policy)
    (T : ℕ → ℕ → ℚ) (hk : Full.cap m ≤ k)

local notation "trees" => fun ω : Legal (base P V k) => ω.val
local notation "full" => (legalInstall P V μ hμ weighted hn m M verify search).catalogue
local notation "gate" => Position.localGate (Position.ordinary T)

include hk in
theorem ordinary_records (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j)
    (z : ((full).layout trees).Column) :
    Observable (measurements P V (fullMain (M := M) (m := m) (FramePlan.direct T) gate))
      (fun ω => ((full).layout trees).records ω z) :=
  local_observable P V μ hμ weighted hn m M verify search T ht
    (by unfold Full.cap at hk; omega) gate (fullGate_value P V μ hμ weighted hn m M T ht hk) z

variable (α : I → ℝ) (s : Site.CoverSeed n m)
local notation "mode" => EndpointMode.coded (Site.rule (heights P V μ hμ false) α s)
local notation "coded" => (legalInstall P V μ hμ mode hn m M verify search).catalogue
local notation "probe" => Position.codedGate (Position.compressed T M)

include hk in
theorem compressed_records (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ false).T h j)
    (z : ((coded).layout trees).Column) :
    Observable (measurements P V (codedMain (m := m) (FramePlan.coded T M) probe))
      (fun ω => ((coded).layout trees).records ω z) :=
  coded_observable P V μ hμ hn m M verify search T (by unfold Full.cap at hk; omega)
    α s ht probe (compressedGate_value P V μ hμ hn m M T ht hk) z

end
end IntervalSums.TurnRead.Physical.Build.Closed
