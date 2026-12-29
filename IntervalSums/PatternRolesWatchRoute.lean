/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verification positions and their physical cells

Every distance has one position for each step up to a meeting, and
one for each retained depth below the source. These positions use
different summands of the catalogue from all target grids.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Finset Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m e P : ℕ} {R V Ω Z : Type}

abbrev Route (m : ℕ) :=
  Σ k : Fin (Full.cap m), Fin (1+k.val) ⊕ Fin (m+1)

namespace Route

def source (d : Route m) : Source m :=
  ⟨d.1,Sum.map id Sum.inl d.2⟩

def recover (s : Source m) : Option (Route m) :=
  match s.2 with
  | .inl i => some ⟨s.1,.inl i⟩
  | .inr (.inl t) => some ⟨s.1,.inr t⟩
  | .inr (.inr _) => none

theorem recover_source (d : Route m) : recover (source d) = some d := by
  rcases d with ⟨k,i|i⟩ <;> rfl

theorem injective : Function.Injective (source (m := m)) := by
  intro x y he
  exact Option.some.inj ((recover_source x).symm.trans
    ((congrArg recover he).trans (recover_source y)))

theorem disjoint (d : Route m) (u : Role m) (k : Fin (Full.cap m)) :
    source d ≠ grid u k := by
  intro he
  have hn := recover_source d
  rw [he] at hn
  contradiction

def level (d : Route m) : Option (Fin (m+1)) :=
  match d.2 with
  | .inl _ => none
  | .inr t => some t

theorem row (d : Route m) :
    RawRole.allocation (family m) (source d).2 = Origin.row d.1 (level d) := by
  rcases d with ⟨k,i|i⟩ <;> rfl

variable (d : Route m) (A : Origin P Ω d.1) (p : Policy)
    (s : Origin.Scope d.1)

def cell (he : s.level = level d) (take : Z → A.Trace s) :
    CellRead P Ω Z A.headers (source d) := by
  rcases d with ⟨k,i|i⟩
  · rcases s with ⟨l,K,hb,hk⟩
    change l = none at he
    subst l
    exact ⟨Holder.phys A.headers (source ⟨k,.inl i⟩) A.W A.hz A.seed,
      fun z => inspect (Origin.topRow k) A.H A.W A.hz A.seed p.α p.u hb hk (take z),
      fun z => inspectOnly (Origin.topRow k) A.H A.W A.hz A.seed p.α p.u hb hk (take z)⟩
  · rcases s with ⟨l,K,hb,hk⟩
    change l = some i at he
    subst l
    exact A.watchedCell p _ take

theorem weight (he : s.level = level d) (take : Z → A.Trace s) (z : Z) (ω : Ω) :
    ((cell d A p s he take).read z).weight ω =
      if A.scan p s ω = take z then 1 else 0 := by
  rcases d with ⟨k,i|i⟩
  · rcases s with ⟨l,K,hb,hk⟩
    change l = none at he
    subst l
    exact inspect_weight (Origin.topRow k) A.H A.W A.hz A.seed p.α p.u hb hk (take z) ω
  · rcases s with ⟨l,K,hb,hk⟩
    change l = some i at he
    subst l
    exact inspect_weight ((family m).verify k i) A.H A.W A.hz A.seed p.α p.u hb hk (take z) ω

end Route
end
end IntervalSums.Upper.NamedKey.PatternRoles
