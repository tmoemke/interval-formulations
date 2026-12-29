/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical witnesses at a legal occurrence and along an edge

On a nonzero view every path of the realized node has a verification
slot. Two labelled occurrences of the same legal tree use identical
physical data for the grid sources they share along a grammar edge.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (mode : EndpointMode) (hn : 0 < n)
    (verify : ∀ (v : Choice P V k) (w : Key n m M), (routing P V v w).Y → Policy)
    (search : ∀ (v : Choice P V k) (_ : Key n m M),
      Reserved (distances P V m v) (level P V v) → Bool → Policy)

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "trees" => fun ω : Ω => ω.val
local notation "place" => legalPlacement (k := k) P V μ hμ mode hn m
local notation "plant" => legalInstall P V μ hμ mode hn m M verify search
local notation "routes" => fun v : Tuple => fun w : Key n m M => routing P V v w

theorem legal_fixed
    (verify' : ∀ (v : Tuple) (w : Key n m M), (routing P V v w).Y → Policy)
    (search' : ∀ (v : Tuple) (_ : Key n m M),
      Reserved (distances P V m v) (level P V v) → Bool → Policy) :
    (plant).catalogue.layout trees =
      (legalInstall P V μ hμ mode hn m M verify' search').catalogue.layout trees :=
  Placement.same_layout place routes (fun _ _ _ => .blank) (distances P V m) (level P V)
    verify search trees verify' search'

theorem legal_covered (v : Tuple) (w : Key n m M)
    (z : ((plant).sites v w).watch.Transcript) (ω : Ω)
    (label : (Decorated.src v).2 ≠ none)
    (hz : ((plant).catalogue.view trees v w z).mass ω ≠ 0) :
    ∃ r, legalNode P V m v ω = some r ∧ r.X = legalRanks P V ω ∧
      (Decorated.src v).2 = some (Turns.memory k r.x) ∧
      ∀ p : r.X.Paths m (level P V v) r.x,
        ∃ j : (routing P V v w).Y, (routing P V v w).slot j = Paths.slot Cuts.colors p := by
  obtain ⟨⟨hc,hw⟩,_⟩ := (Placement.present_iff place routes (fun _ _ _ => .blank)
    (distances P V m) (level P V) verify search trees v w z ω).mp hz
  have hv : labelled P V v ω := ⟨hc,label⟩
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  refine ⟨r,hr,hX,legal_memory P V v ω hv r hX,fun p => ⟨⟨Paths.slot Cuts.colors p,?_⟩,rfl⟩⟩
  exact Cuts.enabled (legalNode P V m v) (heights P V μ hμ mode) hn r hr w hw p

theorem legal_linked (v v' : Tuple) (w w' : Key n m M) (ω : Ω)
    (hv : labelled P V v ω) (hv' : labelled P V v' ω)
    (child : (Decorated.kids v').Has (Decorated.src v))
    (hw : w.1 = ((place) v).choose M ω)
    (hw' : w'.1 = ((place) v').choose M ω) (seed : w.2 = w'.2) :
    ∃ r, legalNode P V m v ω = some r ∧ r.X = legalRanks P V ω ∧
      (Decorated.src v).2 = some (Turns.memory k r.x) ∧
      ∀ (z : Linked m) (a : Bool) (i : ℕ),
      i ∈ r.X.occupied (level P V v + z.val.1.val) →
      Cuts.indicates z.val.2.1 a i (r.x/2^z.val.1.val) →
      ∀ b : Fin (Full.cap m),
        (((place) v').data w' (paddedColors ((parent z).2.1,a)) (grid (parent z) b)).point ω =
        (((place) v).data w (paddedColors (z.val.2.1,a)) (grid z.val b)).point ω := by
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  obtain ⟨r',hr',hX'⟩ := legal_selected P V m v' ω hv'
  obtain ⟨_,hu,hl,hh⟩ := (Schedule.occupied (carries k) ω.property.2 hv'.1 child).1 hv.2
  refine ⟨r,hr,hX,legal_memory P V v ω hv r hX,?_⟩
  intro z a i hi he b
  exact Cuts.on_edge r r' (hX'.trans hX.symm) hu hl (Nat.succ_le_succ hh) z a i hi he
    (legalNode P V m v) (legalNode P V m v') (heights P V μ hμ mode) hn hr hr' w w' hw hw' seed b

end
end IntervalSums.TurnRead.Physical.Build.Closed
