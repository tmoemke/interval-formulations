/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnStart
public import IntervalSums.ReservedPorts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical address marks at every reserved role

Both marks of a sampled address use the anchor coordinates at the target
height. Along an inherited live role the source points and policies agree,
so the entire function assigning a pair of marks agrees, even for an
address outside the child's interval or the padding symbol.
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

def anchorCut (v : Choice P V k) (j : Role m) (a : Bool) : Option Z → ℝ
  | none => 0
  | some z =>
    let d := heights P V μ hμ weighted
    d.T (PatternRoles.height (level P V v) j) (d.anchor ((P.addr z).index,a))

@[simp] theorem anchorCut_none (v : Choice P V k) (j : Role m) (a : Bool) :
    anchorCut P V μ hμ weighted v j a none = 0 := rfl

theorem anchorCut_some (v : Choice P V k) (j : Role m) (a : Bool) (z : Z) :
    let d := heights P V μ hμ weighted
    anchorCut P V μ hμ weighted v j a (some z) =
      d.T (PatternRoles.height (level P V v) j) (d.anchor ((P.addr z).index,a)) := rfl

def reservedCode (α : I → ℝ) (v : Choice P V k) (w : Key n m M)
    (j : Reserved (distances P V m v) (level P V v)) (ω : AcceptedWord P × Fin (2^V.H)) :
    Option Z → Draw.PairMarked (Option Z)
      (q (distances P V m v) (level P V v) j.val) j.val.2.2.val :=
  Draw.pairCode
    (grid_at (Function.Embedding.refl _) _ _ _ j.property false)
    (grid_at (Function.Embedding.refl _) _ _ _ j.property true)
    ((gridOrigin P V hε hε' μ hμ weighted hn v w j.val false).vector
      (search P V hε hε' μ hμ weighted hn α v w j.val false) ω)
    ((gridOrigin P V hε hε' μ hμ weighted hn v w j.val true).vector
      (search P V hε hε' μ hμ weighted hn α v w j.val true) ω)
    (anchorCut P V μ hμ weighted v j.val false) (anchorCut P V μ hμ weighted v j.val true)

@[simp] theorem reservedCode_fst (α : I → ℝ) (v : Choice P V k) (w : Key n m M)
    (j : Reserved (distances P V m v) (level P V v)) (ω : AcceptedWord P × Fin (2^V.H))
    (z : Option Z) : (reservedCode P V hε hε' μ hμ weighted hn α v w j ω z).1 = z := rfl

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

variable (v v' : Choice P V k) (w w' : Key n m M) (ω : AcceptedWord P × Fin (2^V.H))
    (hv : here P V hε hε' v ω) (hv' : here P V hε hε' v' ω)
    (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω)
    (hk : m + Full.cap m ≤ k)

theorem anchorCut_parent (hu : level P V v' = level P V v + 1) (j : Linked m) (a : Bool) :
    anchorCut P V μ hμ weighted v' (parent j) a = anchorCut P V μ hμ weighted v j.val a := by
  funext z
  cases z with
  | none => rfl
  | some z => rw [anchorCut,anchorCut,hu,height_parent]

include hv hv' child hk in
theorem linked_parameters :
    level P V v' = level P V v + 1 ∧
    Agrees (distances P V m v) (distances P V m v') (level P V v) := by
  have ha := (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec
  obtain ⟨hb,hf⟩ := Schedule.occupied (carries k) ha.1.2 hv'.1 child
  exact ⟨(hb hv.2).2.1,inherited (turn := id) hk hb hf hv.2⟩

include hv hv' child hk in
theorem linked_active (j : Linked m)
    (ha : Active (distances P V m v) (level P V v) j.val) :
    Active (distances P V m v') (level P V v') (parent j) := by
  obtain ⟨hu,hd⟩ := linked_parameters P V hε hε' v v' ω hv hv' child hk
  rw [hu]
  exact (active_parent hd j ha).1

include hv hv' child hw hw' hk in
theorem gridOrigin_edge (weight : Z → ℝ) (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val)
    (a : Bool) :
    HEq ((gridOrigin P V hε hε' μ hμ weighted hn v' w' (parent j) a).point ω)
      ((gridOrigin P V hε hε' μ hμ weighted hn v w j.val a).point ω) := by
  obtain ⟨hu,hd⟩ := linked_parameters P V hε hε' v v' ω hv hv' child hk
  unfold gridOrigin
  rw [hu,distance_parent hd]
  exact heq_of_eq (live_linked P V hε hε' μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' weight seed j live a _)

include hv hv' child hw hw' hk in
theorem reservedCode_edge [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val)
    (hp : Active (distances P V m v') (level P V v') (parent j)) :
    HEq (reservedCode P V hε hε' μ hμ weighted hn α v' w' ⟨parent j,hp⟩ ω)
      (reservedCode P V hε hε' μ hμ weighted hn α v w ⟨j.val,live.1⟩ ω) := by
  obtain ⟨hu,hd⟩ := linked_parameters P V hε hε' v v' ω hv hv' child hk
  have he (a : Bool) :
      distance (distances P V m v') (level P V v') (parent j) a =
        distance (distances P V m v) (level P V v) j.val a := by rw [hu,distance_parent hd]
  have hq : q (distances P V m v') (level P V v') (parent j) =
      q (distances P V m v) (level P V v) j.val := by rw [q,q,hu,common_parent hd]
  have hg := gridOrigin_edge P V hε hε' μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' hk weight seed j live
  have hs := (certified_edge P V hε hε' μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' hk weight α j).2.2
  have hc := anchorCut_parent P V μ hμ weighted v v' hu j
  unfold reservedCode
  exact pairCode_heq ω _ _ _ _ _ _ _ _ (he false) (he true) hq rfl
    (hg false) (hg true) (hs false) (hs true) (hc false) (hc true)

include hv hv' child hw hw' hk in
theorem reservedCode_edge_auto [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (seed : w.2 = w'.2) (j : Linked m)
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val) :
    HEq (reservedCode P V hε hε' μ hμ weighted hn α v' w'
      ⟨parent j,linked_active P V hε hε' v v' ω hv hv' child hk j live.1⟩ ω)
      (reservedCode P V hε hε' μ hμ weighted hn α v w ⟨j.val,live.1⟩ ω) :=
  reservedCode_edge P V hε hε' μ hμ weighted hn v v' w w' ω hv hv' child hw hw'
    hk weight α seed j live _

include hv hv' child hw hw' hk in
theorem reservedCode_outgoing [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (seed : w.2 = w'.2) (vp : Picked P V k hε hε' v') (i : Flow.System.Port)
    (hi : (TurnRead.base P V k).port v' i = some (src v)) (ho : i ≠ .source)
    (j : IncomingAt m id (src v))
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val.val) :
    HEq (reservedCode P V hε hε' μ hμ weighted hn α v' w'
      (pickPort P V k hε hε' hk vp i hi j) ω)
      (reservedCode P V hε hε' μ hμ weighted hn α v w ⟨j.val.val,j.property.2⟩ ω) := by
  have he := reservedCode_edge_auto P V hε hε' μ hμ weighted hn v v' w w' ω hv hv'
    child hw hw' hk weight α seed j.val live
  cases i
  · contradiction
  · exact he
  · exact he

include hk in
theorem reservedCode_start (weight : Z → ℝ) (α : I → ℝ)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (hz : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0)
    (j : Reserved (distances P V m v) (level P V v))
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val)
    (hj : j.val.1.val = 0) :
    reservedCode P V hε hε' μ hμ weighted hn α v w j ω =
      Draw.pairCode
        (grid_at (Function.Embedding.refl _) _ _ _ j.property false)
        (grid_at (Function.Embedding.refl _) _ _ _ j.property true)
        (forecast P V hε hε' μ hμ weighted hn α v w z j.val false)
        (forecast P V hε hε' μ hμ weighted hn α v w z j.val true)
        (anchorCut P V μ hμ weighted v j.val false)
        (anchorCut P V μ hμ weighted v j.val true) := by
  have he := forecast_eq P V hε hε' μ hμ weighted hn α v w z raw ω hz hk weight j.val live hj
  rw [he false,he true]
  rfl

end
end IntervalSums.TurnRead.Physical
