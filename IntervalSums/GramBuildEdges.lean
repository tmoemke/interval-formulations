/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersEdges
public import IntervalSums.GridWatch
public import IntervalSums.CertifiedRouting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Placement, verification and matching physical data on legal trees
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

theorem absent (v : Choice P V k) (ω : Legal (TurnRead.base P V k))
    (m : ℕ) (hv : ¬ labelled P V v ω) : legalNode P V m v ω = none :=
  dif_neg hv

/-- Placement using the occurrence decoded in the given legal tree. -/
abbrev placement (v : Choice P V k) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (mode : EndpointMode) (hn : 0 < n) (m : ℕ) :=
  legalPlacement P V μ hμ mode hn m v

def table (v : Choice P V k) (w : Key n m M) :=
  Cuts.offers (placement P V v μ hμ weighted hn m) w
    (level P V v) (distances P V m v)

def localSchedule (weight : Z → ℝ) (v : Choice P V k) (w : Key n m M) :=
  Cuts.schedule (heights P V μ hμ weighted) (table P V μ hμ weighted hn v w)
    P weight (distancesAt m id) (src v)

def search (α : I → ℝ) (v : Choice P V k) (w : Key n m M) :=
  Cuts.searchAt (heights P V μ hμ weighted) (level P V v) (table P V μ hμ weighted hn v w) α

variable (v v' : Choice P V k) (w w' : Key n m M) (ω : Legal (TurnRead.base P V k))
    (hv : labelled P V v ω) (hv' : labelled P V v' ω)
    (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V v' μ hμ weighted hn m).choose M ω)

include hv hv' child hw hw' in
theorem certified_edge [Fintype Z] (hk : m + Full.cap m ≤ k) (weight : Z → ℝ)
    (α : I → ℝ) (j : Linked m) :
    let s := localSchedule P V μ hμ weighted hn weight v w
    let s' := localSchedule P V μ hμ weighted hn weight v' w'
    s'.group (src v') (parent j) = s.group (src v) j.val ∧
      (s'.group (src v') (parent j)).law (src v).1.lo.val ((src v).1.hi.val+1) =
        s.address (src v) j.val ∧
      ∀ a, search P V μ hμ weighted hn α v' w' (parent j) a =
        search P V μ hμ weighted hn α v w j.val a := by
  intro s s'
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  obtain ⟨r',hr',hX'⟩ := legal_selected P V m v' ω hv'
  obtain ⟨hb,hf⟩ := Schedule.occupied (carries k) ω.property.2 hv'.1 child
  obtain ⟨_,hu,hl,hh⟩ := hb hv.2
  have hd : Agrees (distances P V m v) (distances P V m v') (src v).1.level.val :=
    inherited (turn := id) hk hb hf hv.2
  have ht : table P V μ hμ weighted hn v' w' (parent j).1 =
      table P V μ hμ weighted hn v w j.val.1 :=
    Cuts.inherited_offers r r' (hX'.trans hX.symm) hu hl (Nat.succ_le_succ hh)
      (fun x => legalNode P V m v x) (fun x => legalNode P V m v' x)
      (heights P V μ hμ weighted) hn hr hr' w w' hw hw' (distances P V m v) (distances P V m v') hd j
  exact Cuts.match_edge P (heights P V μ hμ weighted) (distancesAt m id) (src v) (src v')
    (table P V μ hμ weighted hn v w) (table P V μ hμ weighted hn v' w')
    weight α hu hd j ht

include hv hv' child hw hw' in
theorem live_linked (weight : Z → ℝ) (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val)
    (a : Bool) (b : Fin (Full.cap m)) :
    ((placement P V v' μ hμ weighted hn m).data w'
      (paddedColors ((parent j).2.1,a)) (grid (parent j) b)).point ω =
    ((placement P V v μ hμ weighted hn m).data w
      (paddedColors (j.val.2.1,a)) (grid j.val b)).point ω := by
  obtain ⟨r,hr,_,_,hp⟩ := legal_linked P V μ hμ weighted hn v v' w w' ω
    hv hv' child hw hw' seed
  by_cases ha : j.val.2.1.val a = some true
  · obtain ⟨z,_,_,hz,hpat,_⟩ := live.2
    let d := heights P V μ hμ weighted
    have hc : Cuts.decideSide d (src v).1.level.val (distances P V m v)
        (table P V μ hμ weighted hn v w)
        (RankData.level P d.levels z) a (d.anchor ((P.addr z).index,a)) = some true :=
      (congrFun hpat a).trans ha
    change RankData.level P d.levels z = _ at hz
    rw [hz] at hc
    obtain ⟨i,hi,he⟩ := Cuts.chosen_source (fun x => legalNode P V m v x) d hn
      r hr w hw (distances P V m v) j.val a true _ ha hc
    exact hp j a i hi he b
  · exact hp j a _ (r.X.ancestor_mem r.occ j.val.1.val) (by simp [Cuts.indicates,ha]) b

variable (α : I → ℝ) (v : Choice P V k) (w : Key n m M)

def verify (y : (routing P V v w).Y) : Policy :=
  Cuts.pathPolicy (placement P V v μ hμ weighted hn m) w
    (heights P V μ hμ weighted) (level P V v) α ((routing P V v w).slot y)

def watch :=
  Cuts.monitor (placement P V v μ hμ weighted hn m) w
    (heights P V μ hμ weighted) (level P V v) α id
    ((src v).2.getD (Turns.memory k 0))

def compareAt (j : Reserved (distances P V m v) (level P V v)) (a : Bool) :=
  search P V μ hμ weighted hn α v w j.val a

def installed :=
  legalInstall (k := k) P V μ hμ weighted hn m M
    (fun v w => verify P V μ hμ weighted hn α v w)
    (fun v w => compareAt P V μ hμ weighted hn α v w)

theorem installed_fixed (β : I → ℝ) :
    (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.layout
      (fun ω : Legal (TurnRead.base P V k) => ω.val) =
      (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn β).catalogue.layout
      (fun ω : Legal (TurnRead.base P V k) => ω.val) :=
  legal_fixed (k := k) (m := m) (M := M) P V μ hμ weighted hn
    (fun v w => verify P V μ hμ weighted hn α v w)
    (fun v w => compareAt P V μ hμ weighted hn α v w)
    (fun v w => verify P V μ hμ weighted hn β v w)
    (fun v w => compareAt P V μ hμ weighted hn β v w)

variable (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (ω : Legal (TurnRead.base P V k))

theorem present_iff :
    ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      (fun ω : Legal (TurnRead.base P V k) => ω.val) v w z).mass ω ≠ 0 ↔
      (0 < ω.val.count v ∧
        w.1 = (placement P V v μ hμ weighted hn m).choose M ω) ∧
      z = (watch P V μ hμ weighted hn α v w).actual ω :=
  Placement.present_iff (fun v => placement P V v μ hμ weighted hn m)
    (fun v w => routing P V v w) (fun _ _ _ => .blank) (distances P V m) (level P V)
    (fun v w => verify P V μ hμ weighted hn α v w)
    (fun v w => compareAt P V μ hμ weighted hn α v w)
    (fun ω : Legal (TurnRead.base P V k) => ω.val) v w z ω

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
