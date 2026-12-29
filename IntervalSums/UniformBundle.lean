/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing installations after changing endpoint tests

A tagged tuple determines all the physical rows at every fixed seed.
The verification policies and grid policies can still be chosen after
the objective is given.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Supply
open Classical GridFit
noncomputable section

variable {m M e : ℕ} {Ω : Type}

def bundleAt (A : Supply m M e Ω) (k : Distance m) (h : ℕ)
    (v : A.Y → Policy) (p : Reserved k h → Bool → Policy) (b : Fin e) : Bundle m M Ω :=
  let a := (A.site k h v p).frame.atLayer b
  ⟨a.H,fun i => (a.atCell i).data⟩

theorem bundleAt_eq {A B : Supply m M e Ω} (k : Distance m) (h : ℕ)
    (v : A.Y → Policy) (v' : B.Y → Policy)
    (p p' : Reserved k h → Bool → Policy) (b : Fin e) (he : A = B) :
    A.bundleAt k h v p b = B.bundleAt k h v' p' b := by
  subst B
  have hh := (A.watch v).same_atLayer v' A.fallback (A.orig k h p) p' A.cells b
  exact congrArg (fun z : Stored m M Ω => (⟨z.H,z.rows⟩ : Bundle m M Ω)) hh.stored_eq

end
end IntervalSums.Upper.NamedKey.PatternRoles.Supply

namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Heights
open Classical
noncomputable section
variable {n m H e : ℕ} {I Ω : Type} [Fintype I] (D : Heights n I H)
  (level ref : Fin e → Source m → ℕ)
  (B : Ω → ∀ b i, Option (Touching n i.1 (ref b i))) (hn : 0 < n)

theorem change_placement {D' : Heights n I H} (he : D'.T = D.T) :
    D'.placement level ref B hn =
      (D.placement level ref B hn).changeMode D'.weighted := by
  unfold Placement.changeMode placement
  congr 1
  funext b i
  exact congrFun he _

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Heights

namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.Uniform Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hn : 0 < n) (r : EndpointRule)

theorem physical_rule :
    (heights P V μ hμ (.coded r)).T = (heights P V μ hμ false).T := by
  funext h t
  simp [Heights.T,heights]

variable (v : Choice P V k)

theorem coded_placement (m : ℕ) :
    placement P V hε hε' v μ hμ (.coded r) hn m =
      (placement P V hε hε' v μ hμ false hn m).changeMode (.coded r) :=
  Heights.change_placement _ _ _ _ hn (physical_rule P V μ hμ r)

variable (W W' : FullKey n m M 16) (s : PhysicalSeeds m M)

theorem coded_supply (h : skeleton W = skeleton W') :
    (placement P V hε hε' v μ hμ (.coded r) hn m).supply (W,s) (routing P V v (W,s)) =
    (placement P V hε hε' v μ hμ false hn m).supply (W',s) (routing P V v (W',s)) := by
  rw [coded_placement]
  exact Placement.supply_eq _ _ _ _ _ h _ _ (routes_eq _ _ _ _ _ _ h)

end
end IntervalSums.TurnRead.Physical

