/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchSize
public import IntervalSums.PairOverlap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared verification data on a port

A single source occurrence on a tuple may feed several smaller
observations. Each is obtained by a partial function of the selected
transcript alone. On a truthful tuple these functions all succeed at
once, and the complete vector agrees with the vector at the other end.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e e' P h n r : ℕ} {R V Y Ω : Type}

/- An origin includes the seed. Equality of observations along a
path also requires agreement about the policy of the searches. -/
abbrev Path (m P : ℕ) (Ω : Type) := Σ k : Fin (Full.cap m), Origin P Ω k × Policy

namespace Path

variable {x y : Path m P Ω}

def smaller (he : x = y) (s : Origin.Scope x.1) (t : Origin.Scope y.1) : Prop := by
  cases he
  exact t.K ⊆ s.K

def read (he : x = y) (s : Origin.Scope x.1) (t : Origin.Scope y.1)
    (ht : smaller he s t) : x.2.1.Trace s → Option (y.2.1.Trace t) := by
  cases he
  exact x.2.1.narrow s t ht

theorem read_scan (he : x = y) (s : Origin.Scope x.1) (t : Origin.Scope y.1)
    (ht : smaller he s t) (ω : Ω) :
    read he s t ht (x.2.1.scan x.2.2 s ω) = some (y.2.1.scan y.2.2 t ω) := by
  cases he
  exact x.2.1.narrow_scan x.2.2 s t ht ω

end Path

namespace Watch

def path (d : Watch m e P Ω V) (j : V) : Path m P Ω :=
  ⟨(d.slot j).2.1,d.data j,d.policy j⟩

set_option genInjectivity false in
structure Restriction (d : Watch m e P Ω V) (b : Watch m e' P Ω Y) where
  fromTuple : Y → V
  same : ∀ j, d.path (fromTuple j) = b.path j
  subset : ∀ j, Path.smaller (same j) (d.scope (fromTuple j)) (b.scope j)

namespace Restriction

variable {d : Watch m e P Ω V} {b : Watch m e' P Ω Y} (f : Restriction d b)

def agrees (z : d.Transcript) (w : b.Transcript) :=
  ∀ j, Path.read (f.same j) (d.scope (f.fromTuple j)) (b.scope j) (f.subset j)
    (z (f.fromTuple j)) = some (w j)

def transfer (z : d.Transcript) : Option b.Transcript :=
  if he : ∃ w, f.agrees z w then some he.choose else none

theorem actual (ω : Ω) : f.transfer (d.actual ω) = some (b.actual ω) := by
  have he : f.agrees (d.actual ω) (b.actual ω) := fun j =>
    Path.read_scan (f.same j) _ _ (f.subset j) ω
  have ha : ∃ w, f.agrees (d.actual ω) w := ⟨_,he⟩
  rw [transfer,dif_pos ha]
  exact congrArg some (funext fun j => Option.some.inj ((ha.choose_spec j).symm.trans (he j)))

end Restriction

variable (d : Watch m e P Ω V) (H : PhysicalHeaders m)
    {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)
    (c : Fin 16 ↪ Fin e) (gate : Ω → Prop) (header : Fin e → Context n m P r)

theorem selected [NeZero e] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0) : gate ω ∧ z = d.actual ω := by
  rw [d.mass] at hz
  exact of_not_not fun h => hz (if_neg h)

theorem shared [NeZero e] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0)
    (b : Watch m e' P Ω Y) (f : d.Restriction b) :
    f.transfer z = some (b.actual ω) := by
  rw [(d.selected H a c gate header hz).2,f.actual]

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles
