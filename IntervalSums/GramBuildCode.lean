/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReservedCode
public import IntervalSums.GramBuildEdges
public import IntervalSums.GramBuildPort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Distances, forecasts and inherited address marks on legal trees
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.PatternRoles
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (v : Choice P V k)
    (ω : Legal (TurnRead.base P V k)) (hv : labelled P V v ω)
    (r : Node P V v m) (hX : r.X = legalRanks P V ω) (hk : m + Full.cap m ≤ k)

include hv hX hk

theorem ancestor_lookup (t : ℕ) (ht : t ≤ m) (a : Bool) :
    distances P V m v (level P V v + t) a =
      lookup V.H m (level P V v + t) (Turns.memory _ (r.x / 2^t)) a := by
  have hw : t + Full.cap m ≤ k := (Nat.add_le_add_right ht _).trans hk
  unfold distances distancesAt level
  rw [legal_memory P V v ω hv r hX,Nat.add_sub_cancel_left]
  exact congrArg (fun u => lookup V.H m ((src v).1.level.val + t) u a) (ancestor_memory hw r.x)

theorem ancestor_distance_meet (t : ℕ) (ht : t ≤ m) (a : Bool)
    (hp : 0 < (distances P V m v (level P V v + t) a).val) (i : ℕ)
    (hi : if a then r.x / 2^t + 1 = i else i + 1 = r.x / 2^t) :
    let d := (distances P V m v (level P V v + t) a).val
    r.x / 2^t / 2^d = i / 2^d ∧ ∀ s, s < d → r.x / 2^t / 2^s ≠ i / 2^s := by
  rw [ancestor_lookup P V v ω hv r hX hk t ht a] at hp ⊢
  exact (lookup_positive_record hp).neighbor_meet (Fin.isLt _)
    (Nat.mul_div_cancel _ (Nat.two_pow_pos _)) hi

theorem distance_meet (a : Bool)
    (hp : 0 < (distances P V m v (level P V v) a).val) (i : ℕ)
    (hi : if a then r.x + 1 = i else i + 1 = r.x) :
    let d := (distances P V m v (level P V v) a).val
    r.x / 2^d = i / 2^d ∧ ∀ t, t < d → r.x / 2^t ≠ i / 2^t := by
  simpa only [Nat.add_zero,pow_zero,Nat.div_one] using
    ancestor_distance_meet P V v ω hv r hX hk 0 (Nat.zero_le _) a hp i
      (by simpa only [pow_zero,Nat.div_one] using hi)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets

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

variable (v : Choice P V k) (w : Key n m M) (ω : Legal (TurnRead.base P V k))
    (hv : labelled P V v ω)
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (hk : m + Full.cap m ≤ k) (weight : Z → ℝ)

include hv hw hk in
theorem live_source (r : Node P V v m) (hr : legalNode P V m v ω = some r)
    (hX : r.X = legalRanks P V ω) (j : Role m)
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j)
    (a : Bool) :
    let b := distance (distances P V m v) (level P V v) j a
    let x := r.x / 2^j.1.val
    ∃ i, i ∈ r.X.occupied (level P V v+j.1.val) ∧ Cuts.indicates j.2.1 a i x ∧
      (i ≠ x → (∀ t, t < b.val → i/2^t ≠ x/2^t) ∧ i/2^b.val = x/2^b.val) := by
  intro b x
  by_cases ha : j.2.1.val a = some true
  · obtain ⟨z,_,_,hz,hpat,_⟩ := live.2
    let d := heights P V μ hμ weighted
    have hc : Cuts.decideSide d (level P V v) (distances P V m v)
        (table P V μ hμ weighted hn v w)
        (RankData.level P d.levels z) a (d.anchor ((P.addr z).index,a)) = some true :=
      (congrFun hpat a).trans ha
    change RankData.level P d.levels z = PatternRoles.height (level P V v) j at hz
    rw [hz] at hc
    obtain ⟨i,hi,he⟩ := Cuts.chosen_source (fun x => legalNode P V m v x) d hn
      r hr w hw (distances P V m v) j a true _ ha hc
    refine ⟨i,hi,he,fun _ => ?_⟩
    rw [Cuts.indicates,if_pos ha] at he
    have hpos : 0 < (distances P V m v (level P V v+j.1.val) a).val :=
      (Cuts.chosen d (level P V v) (distances P V m v) _ hc).2.1
    have hm := ancestor_distance_meet P V v ω hv r hX hk
      j.1.val (Nat.le_of_lt_succ j.1.isLt) a hpos i he
    unfold b distance
    rw [if_pos ha]
    exact ⟨fun t ht => Ne.symm (hm.2 t ht),hm.1.symm⟩
  exact ⟨x,r.X.ancestor_mem r.occ j.1.val,by simp [Cuts.indicates,ha],fun h => (h rfl).elim⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets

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

variable (α : I → ℝ) (v : Choice P V k) (w : Key n m M)
    (z : (watch P V μ hμ weighted hn α v w).Transcript)

def forecast (j : Role m) (a : Bool) :=
  let b := distance (distances P V m v) (level P V v) j a
  (watch P V μ hμ weighted hn α v w).forecastAt (Cuts.startSlot b j a) b z

def gridOrigin (j : Role m) (a : Bool) :=
  (placement P V v μ hμ weighted hn m).data w (paddedColors (j.2.1,a))
    (grid j (distance (distances P V m v) (level P V v) j a))

variable (ω : Legal (TurnRead.base P V k))
    (hz : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      (fun ω : Legal (TurnRead.base P V k) => ω.val) v w z).mass ω ≠ 0)
    (hk : m + Full.cap m ≤ k) (weight : Z → ℝ)

include hz hk in
theorem forecast_eq (j : Role m)
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j)
    (hj : j.1.val = 0) (a : Bool) :
    forecast P V μ hμ weighted hn α v w z j a =
      (gridOrigin P V μ hμ weighted hn v w j a).vector
        (search P V μ hμ weighted hn α v w j a) ω := by
  obtain ⟨⟨hc,hw⟩,ht⟩ := (present_iff P V μ hμ weighted hn α v w z ω).mp hz
  have hv : labelled P V v ω := ⟨hc,live.2.choose_spec.1⟩
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  obtain ⟨i,hi,he,hm⟩ := live_source P V μ hμ weighted hn v w ω hv hw
    hk weight r hr hX j live a
  have h0 : r.x/2^j.1.val = r.x := by rw [hj,pow_zero,Nat.div_one]
  rw [h0] at hm
  rw [ht]
  exact Cuts.start_vector (fun x => legalNode P V m v x) (heights P V μ hμ weighted)
    hn r hr w hw (distances P V m v) j a hj i hi he hm α id
      ((src v).2.getD (Turns.memory k 0))

include hz hk in
theorem forecast_value (j : Role m)
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j)
    (hj : j.1.val = 0) (a : Bool) :
    let b := distance (distances P V m v) (level P V v) j a
    let s := (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      (fun ω : Legal (TurnRead.base P V k) => ω.val) v w z
    (s.D (paddedColors (j.2.1,a)) (grid j b)).value ω =
      forecast P V μ hμ weighted hn α v w z j a := by
  rw [forecast_eq P V μ hμ weighted hn α v w z ω hz hk weight j live hj a]
  exact ((placement P V v μ hμ weighted hn m).supply w (routing P V v w)).site_value
    (distances P V m v) (level P V v)
    (verify P V μ hμ weighted hn α v w)
    (compareAt P V μ hμ weighted hn α v w) z ⟨j,live.1⟩ a ω

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets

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

def reservedCode (α : I → ℝ) (v : Choice P V k) (w : Key n m M)
    (j : Reserved (distances P V m v) (level P V v)) (ω : Legal (TurnRead.base P V k)) :
    Option Z → Draw.PairMarked (Option Z)
      (q (distances P V m v) (level P V v) j.val) j.val.2.2.val :=
  Draw.pairCode
    (grid_at (Function.Embedding.refl _) _ _ _ j.property false)
    (grid_at (Function.Embedding.refl _) _ _ _ j.property true)
    ((gridOrigin P V μ hμ weighted hn v w j.val false).vector
      (search P V μ hμ weighted hn α v w j.val false) ω)
    ((gridOrigin P V μ hμ weighted hn v w j.val true).vector
      (search P V μ hμ weighted hn α v w j.val true) ω)
    (anchorCut P V μ hμ weighted v j.val false) (anchorCut P V μ hμ weighted v j.val true)

@[simp] theorem reservedCode_fst (α : I → ℝ) (v : Choice P V k) (w : Key n m M)
    (j : Reserved (distances P V m v) (level P V v)) (ω : Legal (TurnRead.base P V k))
    (z : Option Z) : (reservedCode P V μ hμ weighted hn α v w j ω z).1 = z := rfl

private theorem pairCode_heq {q q' l l' : ℕ} {Y Ω : Type} (ω : Ω)
    {a b a' b' : Fin (Full.cap m)}
    (A : Origin M Ω a) (B : Origin M Ω b) (A' : Origin M Ω a') (B' : Origin M Ω b')
    (G : Grid (m-a.val/2) q l) (H : Grid (m-b.val/2) q l)
    (G' : Grid (m-a'.val/2) q' l') (H' : Grid (m-b'.val/2) q' l')
    {p r p' r' : Policy} {x y x' y' : Y → ℝ}
    (ha : a = a') (hb : b = b') (hq : q = q') (hl : l = l')
    (hA : HEq (A.point ω) (A'.point ω)) (hB : HEq (B.point ω) (B'.point ω))
    (hp : p = p') (hr : r = r') (hx : x = x') (hy : y = y') :
    HEq (Draw.pairCode G H (A.vector p ω) (B.vector r ω) x y)
      (Draw.pairCode G' H' (A'.vector p' ω) (B'.vector r' ω) x' y') := by
  subst a' b' q' l' p' r' x' y'
  apply heq_of_eq
  rw [Origin.vector_eq (eq_of_heq hA) p,Origin.vector_eq (eq_of_heq hB) r]

variable (v v' : Choice P V k) (w w' : Key n m M) (ω : Legal (TurnRead.base P V k))
    (hv : labelled P V v ω) (hv' : labelled P V v' ω)
    (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V v' μ hμ weighted hn m).choose M ω)
    (hk : m + Full.cap m ≤ k)

include hv hv' child hk in
theorem linked_parameters :
    level P V v' = level P V v + 1 ∧
    Agrees (distances P V m v) (distances P V m v') (level P V v) := by
  obtain ⟨hb,hf⟩ := Schedule.occupied (carries k) ω.property.2 hv'.1 child
  exact ⟨(hb hv.2).2.1,inherited (turn := id) hk hb hf hv.2⟩

include hv hv' child hk in
theorem linked_active (j : Linked m)
    (ha : Active (distances P V m v) (level P V v) j.val) :
    Active (distances P V m v') (level P V v') (parent j) := by
  obtain ⟨hu,hd⟩ := linked_parameters P V v v' ω hv hv' child hk
  rw [hu]
  exact (active_parent hd j ha).1

include hv hv' child hw hw' hk in
theorem gridOrigin_edge (weight : Z → ℝ) (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val)
    (a : Bool) :
    HEq ((gridOrigin P V μ hμ weighted hn v' w' (parent j) a).point ω)
      ((gridOrigin P V μ hμ weighted hn v w j.val a).point ω) := by
  obtain ⟨hu,hd⟩ := linked_parameters P V v v' ω hv hv' child hk
  unfold gridOrigin
  rw [hu,distance_parent hd]
  exact heq_of_eq (live_linked P V μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' weight seed j live a _)

include hv hv' child hw hw' hk in
theorem reservedCode_edge [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val)
    (hp : Active (distances P V m v') (level P V v') (parent j)) :
    HEq (reservedCode P V μ hμ weighted hn α v' w' ⟨parent j,hp⟩ ω)
      (reservedCode P V μ hμ weighted hn α v w ⟨j.val,live.1⟩ ω) := by
  obtain ⟨hu,hd⟩ := linked_parameters P V v v' ω hv hv' child hk
  have he (a : Bool) :
      distance (distances P V m v') (level P V v') (parent j) a =
        distance (distances P V m v) (level P V v) j.val a := by rw [hu,distance_parent hd]
  have hq : q (distances P V m v') (level P V v') (parent j) =
      q (distances P V m v) (level P V v) j.val := by rw [q,q,hu,common_parent hd]
  have hg := gridOrigin_edge P V μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' hk weight seed j live
  have hs := (certified_edge P V μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' hk weight α j).2.2
  have hc := anchorCut_parent P V μ hμ weighted v v' hu j
  unfold reservedCode
  exact pairCode_heq ω _ _ _ _ _ _ _ _ (he false) (he true) hq rfl
    (hg false) (hg true) (hs false) (hs true) (hc false) (hc true)

include hv hv' child hw hw' hk in
theorem reservedCode_edge_auto [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val) :
    HEq (reservedCode P V μ hμ weighted hn α v' w'
      ⟨parent j,linked_active P V v v' ω hv hv' child hk j live.1⟩ ω)
      (reservedCode P V μ hμ weighted hn α v w ⟨j.val,live.1⟩ ω) :=
  reservedCode_edge P V μ hμ weighted hn v v' w w' ω hv hv' child hw hw'
    hk weight α seed j live _

include hv hv' child hw hw' hk in
theorem reservedCode_outgoing [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (seed : w.2 = w'.2) (vp : Picked P V k v') (i : Flow.System.Port)
    (hi : (TurnRead.base P V k).port v' i = some (src v)) (ho : i ≠ .source)
    (j : IncomingAt m id (src v))
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val.val) :
    HEq (reservedCode P V μ hμ weighted hn α v' w'
      (pickPort P V k hk vp i hi j) ω)
      (reservedCode P V μ hμ weighted hn α v w ⟨j.val.val,j.property.2⟩ ω) := by
  have he := reservedCode_edge_auto P V μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' hk weight α seed j.val live
  cases i
  · contradiction
  · exact he
  · exact he

include hk in
theorem reservedCode_start (weight : Z → ℝ) (α : I → ℝ)
    (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (hz : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      (fun ω : Legal (TurnRead.base P V k) => ω.val) v w z).mass ω ≠ 0)
    (j : Reserved (distances P V m v) (level P V v))
    (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val)
    (hj : j.val.1.val = 0) :
    reservedCode P V μ hμ weighted hn α v w j ω =
      Draw.pairCode
        (grid_at (Function.Embedding.refl _) _ _ _ j.property false)
        (grid_at (Function.Embedding.refl _) _ _ _ j.property true)
        (forecast P V μ hμ weighted hn α v w z j.val false)
        (forecast P V μ hμ weighted hn α v w z j.val true)
        (anchorCut P V μ hμ weighted v j.val false)
        (anchorCut P V μ hμ weighted v j.val true) := by
  have he := forecast_eq P V μ hμ weighted hn α v w z ω hz hk weight j.val live hj
  rw [he false,he true]
  rfl

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
