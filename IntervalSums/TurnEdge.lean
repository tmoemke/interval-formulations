/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnPlacement
public import IntervalSums.NodeIndex
public import IntervalSums.CanonicalMemory

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared physical sources on the shifted grammar

Use the same rank vector on the two incident occurrences. The first
cut identifies each occupied node. Its remembered turns select the
correct verification requests. An indicated occupied source in a
child grid is exactly the same physical point on the parent grid.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem on_edge {n H m u u' P : ℕ} {C C' : Cuts} {Ω I : Type} [Fintype I]
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hX : r'.X = r.X) (hu : u' = u+1) (hl : C'.lo ≤ C.lo) (hh : C.hi ≤ C'.hi)
    (z : Linked m) (a : Bool) (i : ℕ) (hi : i ∈ r.X.occupied (u+z.val.1.val))
    (he : indicates z.val.2.1 a i (r.x/2^z.val.1.val))
    (node : Ω → Option (Realized n H m u C)) (node' : Ω → Option (Realized n H m u' C'))
    (d : Heights n I H) (hn : 0 < n) {ω : Ω} (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (seed : w.2 = w'.2) (k : Fin (Full.cap m)) :
    ((placement node' d hn).data w' (paddedColors ((parent z).2.1,a)) (grid (parent z) k)).point ω =
      ((placement node d hn).data w (paddedColors (z.val.2.1,a)) (grid z.val k)).point ω := by
  subst u'
  exact grid_edge r r' hX (r.parent r' hX rfl hl hh) z a i hi he node node' d hn hr hr'
    w w' hw hw' seed k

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
    (hε : 0 < ε) (hε' : ε ≤ 1) (v v' : Choice P V k)
    (ω : AcceptedWord P × Fin (2^V.H))

theorem memory (hv : here P V hε hε' v ω) (r : Node P V v m) (hX : r.X = shifted P V ω) :
    (src v).2 = some (Turns.memory k r.x) := by
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hv.2
  have ha := (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec
  have he : ∀ t, r.X.r t = rank (pick P V k hε hε' ω) t := by
    intro t
    rw [hX]
    exact (ha.2.2 t).symm
  exact hb.trans (congrArg some (occupied_memory_cuts ha.1 hv.1 hb he r.occ r.cuts rfl))

variable (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : EndpointMode) (hn : 0 < n)
    (w w' : Context n m M (ExpandedPositions.width 16 m))

theorem linked (hv : here P V hε hε' v ω) (hv' : here P V hε hε' v' ω)
    (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω)
    (seed : w.2 = w'.2) :
    ∃ r, node P V hε hε' v ω m = some r ∧ r.X = shifted P V ω ∧
      (src v).2 = some (Turns.memory k r.x) ∧
      ∀ (z : Linked m) (a : Bool) (i : ℕ),
      i ∈ r.X.occupied ((src v).1.level.val+z.val.1.val) →
      Cuts.indicates z.val.2.1 a i (r.x/2^z.val.1.val) →
      ∀ b : Fin (Full.cap m),
        ((placement P V hε hε' v' μ hμ weighted hn m).data w'
          (paddedColors ((parent z).2.1,a)) (grid (parent z) b)).point ω =
        ((placement P V hε hε' v μ hμ weighted hn m).data w
          (paddedColors (z.val.2.1,a)) (grid z.val b)).point ω := by
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' v ω m hv
  obtain ⟨r',hr',hX'⟩ := selected P V hε hε' v' ω m hv'
  have ha := (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec
  obtain ⟨_,hu,hl,hh⟩ := (Schedule.occupied (carries k) ha.1.2 hv'.1 child).1 hv.2
  refine ⟨r,hr,hX,memory P V hε hε' v ω hv r hX,?_⟩
  intro z a i hi he b
  exact Cuts.on_edge r r' (hX'.trans hX.symm) hu hl (Nat.succ_le_succ hh) z a i hi he
    (fun x => node P V hε hε' v x m) (fun x => node P V hε hε' v' x m)
    (heights P V μ hμ weighted) hn hr hr' w w' hw hw' seed b

end
end IntervalSums.TurnRead.Physical
