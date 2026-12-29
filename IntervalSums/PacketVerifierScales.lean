/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two scale exponents of a comparison path

The first exponent measures the source. The second exponent measures
the longer of source and target. Both are present in the short header
and are independent of the comparison policy.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}

def pathScales (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (z : Fin 16 × Route m) : Option (ℕ × ℕ) :=
  (read (fun b i => p.coord b i (p.ref b i)) w.1 z.1 (Route.source z.2)).map
    (fun v => (v.own,v.common))

def blockScales (B D : Marks.Block) (T : ℕ → ℝ) : ℕ × ℕ :=
  (IntervalSums.Grid.exponent (T (B.hi+1) - T B.lo),
   IntervalSums.Grid.exponent (max (T (B.hi+1) - T B.lo) (T (D.hi+1) - T D.lo)))

variable (node : Ω → Option (Realized n H m u C)) [Fintype I] (d : Heights n I H) (hn : 0 < n)
    {ω : Ω} (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

include hr hw in
theorem pathScales_eq (z : r.X.Paths m u r.x) :
    let loc := Paths.slot colors z
    let B := pathBlock colors r.cuts z
    pathScales (placement node d hn) w loc = some
      (blockScales B.source B.target (d.T (levelAt u (Route.source loc.2)))) := by
  intro loc B
  have he : (placement node d hn).block ω loc.1 (Route.source loc.2) = some B := by
    change entries node ω loc.1 (Route.source loc.2) = _
    rw [entries,hr,Option.bind_some]
    exact path_assigned r.cuts r.occ z
  rw [pathScales,hw,Placement.choose,EndpointMode.read_encode,decode_pack,Placement.entry,he]
  simp only [Option.map_some,Touching.view,EndpointMode.adapt]
  split <;> rfl

end
end IntervalSums.RankData.Cuts
