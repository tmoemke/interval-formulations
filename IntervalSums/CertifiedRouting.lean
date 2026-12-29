/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridOffers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Certified groups on the actual shifted grammar

Each tuple uses its own short header and turn field. At every inherited
height the two endpoints agree on the address group, including on an
empty child interval. A certified argument uses a genuine occupied
source. All comparisons at that grid also use the same search policy.
-/
namespace IntervalSums.RankData.Cuts
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem inherited_offers {n H m u u' P : ℕ} {C C' : Cuts} {Ω I : Type} [Fintype I]
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hX : r'.X = r.X) (hu : u' = u+1) (hl : C'.lo ≤ C.lo) (hh : C.hi ≤ C'.hi)
    (node : Ω → Option (Realized n H m u C)) (node' : Ω → Option (Realized n H m u' C'))
    (d : Heights n I H) (hn : 0 < n) {ω : Ω} (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (k k' : Distance m) (hk : Agrees k k' u) (j : Linked m) :
    offers (placement node' d hn) w' u' k' (parent j).1 =
      offers (placement node d hn) w u k j.val.1 := by
  subst u'
  exact offers_parent node node' d hn r r' hr hr' w w' hw hw' k k' hX
    (r.parent r' hX rfl hl hh) hk j

theorem match_edge {n m H D : ℕ} {S A I Z B : Type} [Fintype I] [Fintype Z]
    (P : Instance n A S I Z) (d : Heights n I H) (K : State n H D S B → Distance m)
    (v v' : State n H D S B) (F F' : Offers m) (weight : Z → ℝ) (α : I → ℝ)
    (hu : v'.1.level.val = v.1.level.val+1)
    (hk : Agrees (K v) (K v') v.1.level.val)
    (j : Linked m) (ht : F' (parent j).1 = F j.val.1) :
    let s := schedule d F P weight K v
    let s' := schedule d F' P weight K v'
    s'.group v' (parent j) = s.group v j.val ∧
      (s'.group v' (parent j)).law v.1.lo.val (v.1.hi.val+1) =
        s.address v j.val ∧
      ∀ a, searchAt d v'.1.level.val F' α (parent j) a =
        searchAt d v.1.level.val F α j.val a := by
  intro s s'
  have hp := same_pattern d F P weight K v F' v' hu hk j ht
  refine ⟨s'.group_parent_level s rfl rfl (v := v) (s := v') hu j hp,
    s'.address_parent_level s rfl rfl (v := v) (s := v') hu j hp,?_⟩
  rw [hu]
  exact searchAt_parent d F F' j ht α

end
end IntervalSums.RankData.Cuts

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

def table (v : Choice P V k) (w : Key n m M) :=
  Cuts.offers (placement P V hε hε' v μ hμ weighted hn m) w
    (level P V v) (distances P V m v)

def localSchedule (weight : Z → ℝ) (v : Choice P V k) (w : Key n m M) :=
  Cuts.schedule (heights P V μ hμ weighted) (table P V hε hε' μ hμ weighted hn v w)
    P weight (distancesAt m id) (src v)

def search (α : I → ℝ) (v : Choice P V k) (w : Key n m M) :=
  Cuts.searchAt (heights P V μ hμ weighted) (level P V v) (table P V hε hε' μ hμ weighted hn v w) α

variable (v v' : Choice P V k) (w w' : Key n m M) (ω : AcceptedWord P × Fin (2^V.H))
    (hv : here P V hε hε' v ω) (hv' : here P V hε hε' v' ω)
    (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω)

include hv hv' child hw hw' in
theorem certified_edge [Fintype Z] (hk : m + Full.cap m ≤ k) (weight : Z → ℝ)
    (α : I → ℝ) (j : Linked m) :
    let s := localSchedule P V hε hε' μ hμ weighted hn weight v w
    let s' := localSchedule P V hε hε' μ hμ weighted hn weight v' w'
    s'.group (src v') (parent j) = s.group (src v) j.val ∧
      (s'.group (src v') (parent j)).law (src v).1.lo.val ((src v).1.hi.val+1) =
        s.address (src v) j.val ∧
      ∀ a, search P V hε hε' μ hμ weighted hn α v' w' (parent j) a =
        search P V hε hε' μ hμ weighted hn α v w j.val a := by
  intro s s'
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' v ω m hv
  obtain ⟨r',hr',hX'⟩ := selected P V hε hε' v' ω m hv'
  have ha := (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec
  obtain ⟨hb,hf⟩ := Schedule.occupied (carries k) ha.1.2 hv'.1 child
  obtain ⟨_,hu,hl,hh⟩ := hb hv.2
  have hd : Agrees (distances P V m v) (distances P V m v') (src v).1.level.val :=
    inherited (turn := id) hk hb hf hv.2
  have ht : table P V hε hε' μ hμ weighted hn v' w' (parent j).1 =
      table P V hε hε' μ hμ weighted hn v w j.val.1 :=
    Cuts.inherited_offers r r' (hX'.trans hX.symm) hu hl (Nat.succ_le_succ hh)
      (fun x => node P V hε hε' v x m) (fun x => node P V hε hε' v' x m)
      (heights P V μ hμ weighted) hn hr hr' w w' hw hw' (distances P V m v) (distances P V m v') hd j
  exact Cuts.match_edge P (heights P V μ hμ weighted) (distancesAt m id) (src v) (src v')
    (table P V hε hε' μ hμ weighted hn v w) (table P V hε hε' μ hμ weighted hn v' w')
    weight α hu hd j ht

include hv hv' child hw hw' in
theorem live_linked (weight : Z → ℝ) (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val)
    (a : Bool) (b : Fin (Full.cap m)) :
    ((placement P V hε hε' v' μ hμ weighted hn m).data w'
      (paddedColors ((parent j).2.1,a)) (grid (parent j) b)).point ω =
    ((placement P V hε hε' v μ hμ weighted hn m).data w
      (paddedColors (j.val.2.1,a)) (grid j.val b)).point ω := by
  obtain ⟨r,hr,_,_,hp⟩ := linked P V hε hε' v v' ω μ hμ weighted hn w w'
    hv hv' child hw hw' seed
  by_cases ha : j.val.2.1.val a = some true
  · obtain ⟨z,_,_,hz,hpat,_⟩ := live.2
    let d := heights P V μ hμ weighted
    have hc : Cuts.decideSide d (src v).1.level.val (distances P V m v)
        (table P V hε hε' μ hμ weighted hn v w)
        (RankData.level P d.levels z) a (d.anchor ((P.addr z).index,a)) = some true :=
      (congrFun hpat a).trans ha
    change RankData.level P d.levels z = _ at hz
    rw [hz] at hc
    obtain ⟨i,hi,he⟩ := Cuts.chosen_source (fun x => node P V hε hε' v x m) d hn
      r hr w hw (distances P V m v) j.val a true _ ha hc
    exact hp j a i hi he b
  · exact hp j a _ (r.X.ancestor_mem r.occ j.val.1.val) (by simp [Cuts.indicates,ha]) b

end
end IntervalSums.TurnRead.Physical
