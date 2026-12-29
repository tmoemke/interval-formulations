/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ObservationTransfer
public import IntervalSums.CatalogueObservation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common information at occupied turn states

A child can use a different tuple, with a different alphabet, on the
other side of a join. It suffices to check transfer for two samples
that agree at the *same parent tuple*. Source uniqueness supplies
the other half of the argument.
-/
namespace IntervalSums.TurnRead
open Classical Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit Decorated
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M r e : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) (hε : 0 < ε) (hε' : ε ≤ 1)

abbrev Samples := AcceptedWord P × Fin (2^V.H)
abbrev NodeState (k : ℕ) := State n V.H (Scale.digits ε) S (Fin (2^k))

variable (d : CatalogueData n m M r e (Samples P V) (Choice P V k)) (b : PhysicalSeeds m M)

abbrev obs := d.observations (pick P V k hε hε') (base P V k) b

variable (R : ∀ v, d.Key v b → ∀ w, d.Key w b → Prop)
    (hr : ∀ v j, R v j v j) (ht : ∀ v j w l z c, R v j w l → R w l z c → R v j z c)
    (u : NodeState P V k)

def fromParent : Prop :=
  ∀ p, (kids p).Has u → ∀ x y, 0 < (pick P V k hε hε' x).count p →
    0 < (pick P V k hε hε' y).count p → d.pick x p b = d.pick y p b →
    ∀ v w, 0 < (pick P V k hε hε' x).count v → src v = u →
      0 < (pick P V k hε hε' y).count w → src w = u →
      R v (d.pick x v b) w (d.pick y w b)

include hr ht in
theorem inherit_edge (ha : fromParent P V hε hε' d b R u)
    {x y : Samples P V} {v w : Choice P V k}
    (hv : 0 < (pick P V k hε hε' x).count v) (sv : src v = u)
    (hw : 0 < (pick P V k hε hε' y).count w) (sw : src w = u)
    (he : (obs P V hε hε' d b).token u x = (obs P V hε hε' d b).token u y) :
    R v (d.pick x v b) w (d.pick y w b) := by
  let D := obs P V hε hε' d b
  have hi : ∀ p i, (base P V k).port p i = some u → ∀ z, D.here z p → ∃ t, D.AtSource u z t :=
    fun p i h z hz => (port_unique P V k hε hε' z hz h).exists
  have hs : D.Inherited u R := by
    intro p i h q t hq hh heq a c h₁ h₂
    rcases PatternRoles.Schedule.port_cases i h with hsrc|hchild
    · have h₃ := source_unique P V k hε hε' q h₁.1 hq (h₁.2.trans hsrc.symm)
      have h₄ := source_unique P V k hε hε' t h₂.1 hh (h₂.2.trans hsrc.symm)
      subst a c
      rw [heq]
      exact hr _ _
    exact ha p hchild q t hq hh heq a c h₁.1 h₁.2 h₂.1 h₂.2
  exact D.transport u R hi hr ht hs (v := v) (w := w) ⟨hv,sv⟩ ⟨hw,sw⟩ he

end
end IntervalSums.TurnRead
