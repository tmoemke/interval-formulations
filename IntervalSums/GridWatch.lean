/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridPhysical
public import IntervalSums.ReadSlot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verification and search on the same installed layout

Both readers use the same height coordinates and incidence weights.
Only the header and the slot are consulted to choose a verification
policy. The seed belongs to the physical position at its distance.
-/
namespace IntervalSums.RankData.Cuts
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P L : ℕ} {C : Cuts} {Ω I B : Type} [Fintype I]

def monitor (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (d : Heights n I H) (u : ℕ) (α : I → ℝ) (turn : B → Fin (2^L)) (b : B) :=
  let R := Placement.routes turn u b w.1 (Function.Embedding.refl (Fin 16))
  (p.supply w R).watch (fun y => pathPolicy p w d u α (R.slot y))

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

variable (α : I → ℝ) (v : Choice P V k) (w : Key n m M)

def verify (y : (routing P V v w).Y) : Policy :=
  Cuts.pathPolicy (placement P V hε hε' v μ hμ weighted hn m) w
    (heights P V μ hμ weighted) (level P V v) α ((routing P V v w).slot y)

def watch :=
  Cuts.monitor (placement P V hε hε' v μ hμ weighted hn m) w
    (heights P V μ hμ weighted) (level P V v) α id
    ((src v).2.getD (Turns.memory k 0))

def compareAt (j : Reserved (distances P V m v) (level P V v)) (a : Bool) :=
  search P V hε hε' μ hμ weighted hn α v w j.val a

variable (raw : Choice P V k → Key n m M → Fin 16 →
    Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))

def installed :=
  install P V hε hε' μ hμ weighted hn raw
    (fun v w => verify P V hε hε' μ hμ weighted hn α v w)
    (fun v w => compareAt P V hε hε' μ hμ weighted hn α v w)

theorem installed_fixed (β : I → ℝ) :
    (installed P V hε hε' μ hμ weighted hn α raw).catalogue.layout (pick P V k hε hε') =
      (installed P V hε hε' μ hμ weighted hn β raw).catalogue.layout (pick P V k hε hε') :=
  fixed P V hε hε' μ hμ weighted hn raw
    (fun v w => verify P V hε hε' μ hμ weighted hn α v w)
    (fun v w => compareAt P V hε hε' μ hμ weighted hn α v w)
    (fun v w => verify P V hε hε' μ hμ weighted hn β v w)
    (fun v w => compareAt P V hε hε' μ hμ weighted hn β v w)

variable (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (ω : AcceptedWord P × Fin (2^V.H))

theorem present_iff :
    ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0 ↔
      (0 < (pick P V k hε hε' ω).count v ∧
        w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω) ∧
      z = (watch P V hε hε' μ hμ weighted hn α v w).actual ω :=
  Placement.present_iff (fun v => placement P V hε hε' v μ hμ weighted hn m)
    (fun v w => routing P V v w) raw (distances P V m) (level P V)
    (fun v w => verify P V hε hε' μ hμ weighted hn α v w)
    (fun v w => compareAt P V hε hε' μ hμ weighted hn α v w)
    (pick P V k hε hε') v w z ω

end
end IntervalSums.TurnRead.Physical
