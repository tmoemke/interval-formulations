/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StateOnce
public import IntervalSums.ReservedPorts
public import IntervalSums.TurnObservation
public import IntervalSums.GramTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Port uniqueness and transfer of observations for arbitrary legal derivations
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) (k : ℕ)
    [DecidableEq (Choice P V k)] (ω : Legal (TurnRead.base P V k))
    {v w : Choice P V k} {u : State n V.H (Scale.digits ε) S (Fin (2^k))}

theorem ordinary_source_unique (hv : 0 < ω.val.count v)
    (hw : 0 < ω.val.count w) (he : (src v).1 = (src w).1) : v = w :=
  Ordinary.projected_source_unique (eraseProjection (rules k))
    ω.property.2 hv hw he

theorem source_unique (hv : 0 < ω.val.count v)
    (hw : 0 < ω.val.count w) (he : src v = src w) : v = w :=
  Ordinary.source_unique (eraseProjection (rules k))
    ω.property.2 hv hw he

theorem child_exists (hv : 0 < ω.val.count v)
    (he : (kids v).Has u) :
    ∃ w, 0 < ω.val.count w ∧ src w = u :=
  ω.property.2.child_exists hv he

theorem child_unique (hv : 0 < ω.val.count v)
    (he : (kids v).Has u) :
    ∃! w, 0 < ω.val.count w ∧ src w = u :=
  Ordinary.child_unique (eraseProjection (rules k))
    ω.property.2 hv he

/-- A tuple incident to the source port is the tuple itself. The two
outgoing ports use the same incidence statement as unary children. -/
theorem port_unique (hv : 0 < ω.val.count v)
    {i : Flow.System.Port} (he : (base P V k).port v i = some u) :
    ∃! w, 0 < ω.val.count w ∧ src w = u := by
  cases i with
  | source =>
    have hu : src v = u := Option.some.inj he
    exact ⟨v,⟨hv,hu⟩,fun _ h => source_unique P V k ω h.1 hv (h.2.trans hu.symm)⟩
  | left | right =>
    apply child_unique P V k ω hv
    simp only [Flow.System.port,base,grammar] at he
    cases hk : kids v <;> simp [hk,Flow.Branch.Has] at he ⊢ <;> simp [he]

variable {m : ℕ}

def Picked (v : TurnRead.Choice P V k) : Prop :=
  ∃ ω : Legal (TurnRead.base P V k), 0 < ω.val.count v

theorem picked_occurs (hv : Picked P V k v) : Occurs v := by
  obtain ⟨ω,hω⟩ := hv
  exact occurs_of_valid ω.property.2 hω

variable (hK : m + Full.cap m ≤ k) (hv : Picked P V k v)
    (i : Port) (hi : (TurnRead.base P V k).port v i = some u)

/-- One embedding per grammar tuple and port. Its definition does not
choose a sample from the existential occurrence witness. -/
def pickPort :
    IncomingAt m id u ↪ Reserved (TurnRead.Physical.distances P V m v)
      (TurnRead.Physical.level P V v) :=
  reservedPort hK (TurnRead.carries k) (picked_occurs P V k hv) i hi

theorem pickPort_val (j : IncomingAt m id u) :
    (pickPort P V k hK hv i hi j).val = portRole i j.val := rfl

theorem pickPort_match (j : IncomingAt m id u) :
    PortMatch id v i u j (pickPort P V k hK hv i hi j).val :=
  reservedPort_match hK (TurnRead.carries k) (picked_occurs P V k hv) i hi j

include hv hi in
theorem picked_port :
    ∃ w : TurnRead.Choice P V k, Picked P V k w ∧ src w = u := by
  obtain ⟨ω,hω⟩ := hv
  obtain ⟨w,⟨hw,hs⟩,_⟩ := port_unique P V k ω hω hi
  exact ⟨w,⟨ω,hw⟩,hs⟩

end

noncomputable section
variable {n m k M r e : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]

variable (d : CatalogueData n m M r e (Legal (TurnRead.base P V k)) (Choice P V k)) (b : PhysicalSeeds m M)

abbrev obs := d.observations (fun ω : Legal (TurnRead.base P V k) => ω.val) (base P V k) b

variable (R : ∀ v, d.Key v b → ∀ w, d.Key w b → Prop)
    (hr : ∀ v j, R v j v j) (ht : ∀ v j w l z c, R v j w l → R w l z c → R v j z c)
    (u : NodeState P V k)

def fromParent : Prop :=
  ∀ p, (kids p).Has u → ∀ x y : Legal (TurnRead.base P V k), 0 < x.val.count p →
    0 < y.val.count p → d.pick x p b = d.pick y p b →
    ∀ v w, 0 < x.val.count v → src v = u →
      0 < y.val.count w → src w = u →
      R v (d.pick x v b) w (d.pick y w b)

include hr ht in
theorem inherit_edge (ha : fromParent P V d b R u)
    {x y : Legal (TurnRead.base P V k)} {v w : Choice P V k}
    (hv : 0 < x.val.count v) (sv : src v = u)
    (hw : 0 < y.val.count w) (sw : src w = u)
    (he : (obs P V d b).token u x = (obs P V d b).token u y) :
    R v (d.pick x v b) w (d.pick y w b) := by
  let D := obs P V d b
  have hi : ∀ p i, (base P V k).port p i = some u → ∀ z, D.here z p → ∃ t, D.AtSource u z t :=
    fun p i h z hz => (port_unique P V k z hz h).exists
  have hs : D.Inherited u R := by
    intro p i h q t hq hh heq a c h₁ h₂
    rcases PatternRoles.Schedule.port_cases i h with hsrc|hchild
    · have h₃ := source_unique P V k q h₁.1 hq (h₁.2.trans hsrc.symm)
      have h₄ := source_unique P V k t h₂.1 hh (h₂.2.trans hsrc.symm)
      subst a c
      rw [heq]
      exact hr _ _
    exact ha p hchild q t hq hh heq a c h₁.1 h₁.2 h₂.1 h₂.2
  exact D.transport u R hi hr ht hs (v := v) (w := w) ⟨hv,sv⟩ ⟨hw,sw⟩ he

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
