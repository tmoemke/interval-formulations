/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkName
public import IntervalSums.SeedAverage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verifier's mark information is independent of the random seed

At a truthful tuple the origin at an enabled position is the same
subdivision for every comparison seed. Restrictions of its descriptor
retain that independence even though the replies depend on the seed.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
open Classical PatternRoles GridFit Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m M n e : ℕ} {Ω : Type}

def named {k : Fin (Full.cap m)} (A : Origin M Unit k)
    (s : Origin.Scope k) (i : Fin (perfect (m-k.val/2)).size) : Origin.MarkName M k :=
  ⟨A.H,(A.W ()).retained (A.hz ()) s.K i⟩

theorem data_name (p : Placement n m e Ω) (ω : Ω) (u : Fin e) (j : Source m)
    (σ τ : PhysicalSeeds m M) (ho : (p.block ω u j).isSome)
    (r r' : Policy) (s : Origin.Scope j.1) (i : Fin (perfect (m-j.1.val/2)).size) :
    let A := p.data (p.choose M ω,σ) u j
    let B := p.data (p.choose M ω,τ) u j
    A.nameAt s (A.scan r s ω) i = B.nameAt s (B.scan r' s ω) i := by
  intro A B
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ho
  change named (A.point ω) s i = named (B.point ω) s i
  have he : A.point ω = a.origin (p.coord u j) (p.sep u j) (p.zero u j) σ :=
    p.present (p.choose M ω,σ) u j ω rfl a ha
  have hf : B.point ω = a.origin (p.coord u j) (p.sep u j) (p.zero u j) τ :=
    p.present (p.choose M ω,τ) u j ω rfl a ha
  rw [he,hf]
  rfl

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Placement

