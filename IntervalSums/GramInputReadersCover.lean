/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReaders
public import IntervalSums.GramInputReadersPlan
public import IntervalSums.GramInputReadersEdges
public import IntervalSums.UniformBundle
public import IntervalSums.OccurrenceOnce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage on all legal derivations

The tuple fixes every transcript location. For an ordinary key we
test equality with the header. For a compressed key, agreement with
the skeleton suffices for all of the physical readers. The script
condition is used only by the gate.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Upper.Uniform

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (mode : EndpointMode) (hn : 0 < n) (m M : ℕ)
    (verify : ∀ (v : Choice P V k) (w : Key n m M), (routing P V v w).Y → Policy)
    (search : ∀ (v : Choice P V k) (_ : Key n m M),
      Reserved (distances P V m v) (level P V v) → Bool → Policy)
    (T : ℕ → ℕ → ℚ) (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ mode).T h j)
    (hk : m ≤ k)

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "trees" => fun ω : Ω => ω.val
local notation "cat₀" => (legalInstall P V μ hμ mode hn m M verify search).catalogue
local notation "place" => legalPlacement (k := k) P V μ hμ mode hn m

include ht hk in
theorem frame_coverage (v : Tuple) (w : Key n m M) (g : Ω → Prop)
    (hw : ∀ ω, g ω → skeleton (e := 16) w.1 = skeleton (((place) v).choose M ω))
    (b : Fin 16) :
    (FramePlan.direct T v w.1 w.2 b).Covers trees g (((cat₀).frame v w).atLayer b) := by
  let L := ((place) v).supply w (routing P V v w)
  refine LayerPlan.supply trees g (FramePlan.direct T v w.1 w.2) L ?_
    (distances P V m v) (level P V v) (verify v w) (search v w) b
  exact FramePlan.covers (cuts P V v) (level P V v) T (legalNode P V m v)
    (heights P V μ hμ mode) hn ht w trees g (legalRanks P V)
    (fun ω _ => ω.property) (fun _ _ _ => rfl) hk hw (fun ω _ => legal_exact P V m v ω)

variable [Fintype (Legal (base P V k))]

include ht hk in
theorem local_observable (g : FullGate n m M Tuple)
    (ha : ∀ v w (ω : Ω), 0 < ω.val.count v →
      ((g v w).eval ω.val : ℝ) = if w = ((place) v).choose M ω then 1 else 0)
    (z : ((cat₀).layout trees).Column) :
    Observable (measurements P V (fullMain (FramePlan.direct T) g))
      (fun ω => ((cat₀).layout trees).records ω z) := by
  refine Offered.observable (offer_full trees cat₀ (FramePlan.direct T) g (fun _ _ _ => rfl) ?_
    (fun v ω => Ordinary.once (eraseProjection (rules k)) v ω.property) ha z)
  intro v w s b
  exact frame_coverage P V μ hμ mode hn m M verify search T ht hk v (w,s) _
    (fun ω hω => congrArg (skeleton (e := 16)) hω) b

local notation "unw" => (legalInstall P V μ hμ false hn m M verify search).catalogue
local notation "site" => legalPlacement (k := k) P V μ hμ false hn m
local notation "keyAt" => fun v : Tuple => ((site) v).choose M
local notation "refAt" => fun v : Tuple => fun b i =>
  ((site) v).coord b i (((site) v).ref b i)

def stored :=
  GridFit.Family.fromCodes unw (fun _ x => vacant M x) (fun v ω => skeleton ((keyAt) v ω))

local notation "storage" => stored P V μ hμ hn m M verify search

include hk in
theorem coded_table (ht' : ∀ h j, (T h j : ℝ) = (heights P V μ hμ false).T h j)
    (g : CodedGate n m Tuple)
    (ha : ∀ v w s e (ω : Ω), 0 < ω.val.count v →
      ((g v w s e).eval ω.val : ℝ) = if skeleton ((keyAt) v ω) = w ∧
        ∀ j, Script.accepts s (e j) (points ((refAt) v) ((keyAt) v ω) j) then 1 else 0)
    (z : Upper.Uniform.Table storage) :
    Observable (measurements P V (codedMain (FramePlan.coded T M) g))
      (fun ω => key_table storage trees refAt keyAt ω z) := by
  refine Offered.observable (offer_compressed trees storage (FramePlan.coded T M) refAt
    keyAt g (fun _ _ => rfl) ?_
    (fun v ω => Ordinary.once (eraseProjection (rules k)) v ω.property) ha z)
  intro v w s b i
  have hc := frame_coverage P V μ hμ false hn m M verify search T ht' hk v (vacant M w,s)
    (fun ω => skeleton ((keyAt) v ω) = w)
    (fun ω hω => (skeleton_vacant M w).trans hω.symm) b
  rw [FramePlan.direct_eq,skeleton_vacant] at hc
  exact hc i

variable (r : EndpointRule)

omit [Fintype (Legal (base P V k))] in
theorem change_codes (v : Tuple) :
    legalPlacement P V μ hμ (.coded r) hn m v =
      ((site) v).changeMode (.coded r) :=
  Heights.change_placement _ _ _ _ hn (physical_rule P V μ hμ r)

omit [Fintype (Legal (base P V k))] in
theorem stored_agrees :
    (storage).Agrees trees (legalInstall P V μ hμ (.coded r) hn m M verify search).catalogue := by
  intro v ω _ seed b
  let W := (legalPlacement P V μ hμ (.coded r) hn m v).choose M ω
  let W' := vacant M ((storage).code v ω)
  have he : skeleton W = skeleton W' := by
    refine Eq.trans ?_ (skeleton_vacant M _).symm
    unfold W
    rw [change_codes]
    let d := (site) v
    exact skeleton_encode
      (ExpandedPositions.pack ((refAt) v) (d.entry ω) M) (.coded r) d.mode d.height ((refAt) v)
  have hh : (legalPlacement P V μ hμ (.coded r) hn m v).supply (W,seed) (routing P V v (W,seed)) =
      ((site) v).supply (W',seed) (routing P V v (W',seed)) := by
    rw [change_codes]
    exact Placement.supply_eq _ _ _ _ _ he _ _ (routes_eq _ _ _ _ _ _ he)
  have hb := Supply.bundleAt_eq (distances P V m v) (level P V v)
    (verify v (W,seed)) (verify v (W',seed)) (search v (W,seed)) (search v (W',seed)) b hh
  exact congrArg (fun z => Bundle.point z ω) hb

open Direct

local notation "dataAt" => heights P V μ hμ false
variable (α : I → ℝ) (s : Site.CoverSeed n m)
local notation "codeAt" => EndpointMode.coded (Site.rule (dataAt) α s)
local notation "adapted" => (legalInstall P V μ hμ codeAt hn m M verify search).catalogue

omit [Fintype (Legal (base P V k))] in
theorem recode (v : Tuple) (ω : Ω) :
    (legalPlacement P V μ hμ codeAt hn m v).choose M ω =
      newKey ((site) v).height ((refAt) v) dataAt α s ((keyAt) v ω) := by
  rw [change_codes]
  let d := (site) v
  let x := ExpandedPositions.pack ((refAt) v) (d.entry ω) M
  change (codeAt).encode d.height ((refAt) v) x =
    (codeAt).encode d.height ((refAt) v) ((EndpointMode.ordinary false).encode d.height ((refAt) v) x)
  funext j k
  simp only [EndpointMode.encode]
  split
  · rfl
  cases x j k <;> rfl

include hk in
theorem coded_observable (ht' : ∀ h j, (T h j : ℝ) = (heights P V μ hμ false).T h j)
    (g : CodedGate n m Tuple)
    (ha : ∀ v w t e (ω : Ω), 0 < ω.val.count v →
      ((g v w t e).eval ω.val : ℝ) = if skeleton ((keyAt) v ω) = w ∧
        ∀ j, Script.accepts t (e j) (points ((refAt) v) ((keyAt) v ω) j) then 1 else 0)
    (z : ((adapted).layout trees).Column) :
    Observable (measurements P V (codedMain (FramePlan.coded T M) g))
      (fun ω => ((adapted).layout trees).records ω z) := by
  have he := key_observable storage trees refAt keyAt (fun v => ((site) v).height)
    dataAt α s adapted (stored_agrees P V μ hμ hn m M verify search (Site.rule dataAt α s))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun v ω _ => recode P V μ hμ hn m M α s v ω) z
  exact fun p hp => he p (fun j => coded_table P V μ hμ hn m M verify search T hk ht' g ha j p hp)

end
end IntervalSums.TurnRead.Physical.Build.Closed
