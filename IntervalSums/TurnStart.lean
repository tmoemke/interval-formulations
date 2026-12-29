/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StartVector
public import IntervalSums.LiveSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification transcript determines every starting vector

Fix the objectives, the tuple and one context of its installed catalogue.
The same forecast works for every word and shift contributing to this
context. A live role supplies its own occurrence and distance proofs.
No occupied neighboring block has to be provided by the caller.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

variable (α : I → ℝ) (v : Choice P V k) (w : Key n m M)
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)

def forecast (j : Role m) (a : Bool) :=
  let b := distance (distances P V m v) (level P V v) j a
  (watch P V hε hε' μ hμ weighted hn α v w).forecastAt (Cuts.startSlot b j a) b z

def gridOrigin (j : Role m) (a : Bool) :=
  (placement P V hε hε' v μ hμ weighted hn m).data w (paddedColors (j.2.1,a))
    (grid j (distance (distances P V m v) (level P V v) j a))

variable (raw : Choice P V k → Key n m M → Fin 16 →
    Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (ω : AcceptedWord P × Fin (2^V.H))
    (hz : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0)
    (hk : m + Full.cap m ≤ k) (weight : Z → ℝ)

include hz hk in
theorem forecast_eq (j : Role m)
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j)
    (hj : j.1.val = 0) (a : Bool) :
    forecast P V hε hε' μ hμ weighted hn α v w z j a =
      (gridOrigin P V hε hε' μ hμ weighted hn v w j a).vector
        (search P V hε hε' μ hμ weighted hn α v w j a) ω := by
  obtain ⟨⟨hc,hw⟩,ht⟩ := (present_iff P V hε hε' μ hμ weighted hn α v w raw z ω).mp hz
  have hv : here P V hε hε' v ω := ⟨hc,live.2.choose_spec.1⟩
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' v ω m hv
  obtain ⟨i,hi,he,hm⟩ := live_source P V hε hε' μ hμ weighted hn v w ω hv hw
    hk weight r hr hX j live a
  have h0 : r.x/2^j.1.val = r.x := by rw [hj,pow_zero,Nat.div_one]
  rw [h0] at hm
  rw [ht]
  exact Cuts.start_vector (fun x => node P V hε hε' v x m) (heights P V μ hμ weighted)
    hn r hr w hw (distances P V m v) j a hj i hi he hm α id
      ((src v).2.getD (Turns.memory k 0))

include hz hk in
theorem forecast_value (j : Role m)
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j)
    (hj : j.1.val = 0) (a : Bool) :
    let b := distance (distances P V m v) (level P V v) j a
    let s := (installed P V hε hε' μ hμ weighted hn α raw).catalogue.view (pick P V k hε hε') v w z
    (s.D (paddedColors (j.2.1,a)) (grid j b)).value ω =
      forecast P V hε hε' μ hμ weighted hn α v w z j a := by
  rw [forecast_eq P V hε hε' μ hμ weighted hn α v w z raw ω hz hk weight j live hj a]
  exact ((placement P V hε hε' v μ hμ weighted hn m).supply w (routing P V v w)).site_value
    (distances P V m v) (level P V v)
    (verify P V hε hε' μ hμ weighted hn α v w)
    (compareAt P V hε hε' μ hμ weighted hn α v w) z ⟨j,live.1⟩ a ω

end
end IntervalSums.TurnRead.Physical
