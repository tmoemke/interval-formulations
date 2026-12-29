/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceStable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Changing the sampling and verification policies

The coordinate map, scopes, seeds and physical origins are fixed.
The policies in every grid and every verification cell can vary
independently. The resulting observations and weights may change,
but every physical header and stored row stays the same.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e P h : ℕ} {R V Ω Z Z' : Type}

theorem same_merge (f : Source m → Layer m P Ω Z) (g : Source m → Layer m P Ω Z')
    (hs : ∀ i, (f i).Same (g i)) : (merge f).Same (merge g) := by
  constructor
  · change headers f = headers g
    unfold headers
    congr 1
    · funext k i
      rw [(hs ⟨k,.inl i⟩).1]
    · funext k t
      rw [(hs ⟨k,.inr (.inl t)⟩).1]
    · funext k t l
      rw [(hs ⟨k,.inr (.inr (t,l))⟩).1]
  · intro i
    exact (merge_row f i).trans (((hs i).2 i).trans (merge_row g i).symm)

theorem same_fill (ix : V ↪ Fin e × Source m)
    (f : V → Layer m P Ω Z) (g : V → Layer m P Ω Z')
    (x : Fin e → Layer m P Ω Z) (y : Fin e → Layer m P Ω Z')
    (hf : ∀ j, (f j).Same (g j)) (hx : ∀ b, (x b).Same (y b)) (b : Fin e) :
    (fill ix f x b).Same (fill ix g y b) := by
  apply same_merge
  intro i
  by_cases hj : ∃ j, ix j = (b,i)
  · obtain ⟨j,hj⟩ := hj
    have hu := pick_at ix f x j
    have hv := pick_at ix g y j
    rw [hj] at hu hv
    rw [show pick ix f x b i = f j from hu,show pick ix g y b i = g j from hv]
    exact hf j
  · have hn : ∀ j, ix j ≠ (b,i) := fun j he => hj ⟨j,he⟩
    rw [pick_other ix f x b i hn,pick_other ix g y b i hn]
    exact hx b

theorem Route.same_cell (d : Route m) (A : Origin P Ω d.1)
    (p p' : Policy) (s : Origin.Scope d.1) (he : s.level = Route.level d)
    (x : Z → A.Trace s) (y : Z' → A.Trace s) :
    (Route.cell d A p s he x).data = (Route.cell d A p' s he y).data := by
  rcases d with ⟨k,i|i⟩
  · rcases s with ⟨l,K,hb,hk⟩
    change l = none at he
    subst l
    rfl
  · rcases s with ⟨l,K,hb,hk⟩
    change l = some i at he
    subst l
    rfl

namespace Origins
variable {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)
    (p : R → Bool → Policy)

theorem same_single (j : R × Bool) :
    (a.single (Z := Z) j).Same (({a with policy := p} : Origins P Ω roles k h).single
      (Z := Z') j) := by
  apply Layer.same_single
  rfl

theorem same_packed (c : Fin 16 ↪ Fin e)
    (x : Fin e → Layer m P Ω Z) (y : Fin e → Layer m P Ω Z')
    (hx : ∀ b, (x b).Same (y b)) (b : Fin e) :
    (a.packed c x b).Same (({a with policy := p} : Origins P Ω roles k h).packed c y b) :=
  same_fill (paired roles c k h) _ _ _ _ (a.same_single p) hx b

end Origins

namespace Watch

variable (d : Watch m e P Ω V) (w : V → Policy)

theorem same_single (j : V) :
    (d.single j).Same (({d with policy := w} : Watch m e P Ω V).single j) := by
  apply Layer.same_single
  exact Route.same_cell _ _ _ _ _ _ _ _

theorem same_background (H : PhysicalHeaders m) (b : Fin e) :
    (d.background H b).Same (({d with policy := w} : Watch m e P Ω V).background H b) := by
  apply same_fill d.location d.single ({d with policy := w} : Watch m e P Ω V).single
    (Origins.blank H) (Origins.blank H) (d.same_single w)
  exact fun _ => ⟨rfl,fun _ => HEq.rfl⟩

variable (H : PhysicalHeaders m) {roles : R ↪ Role m} {k : Distance m}
    (a : Origins P Ω roles k h) (p : R → Bool → Policy) (c : Fin 16 ↪ Fin e)

/-- Both policy arrays may be replaced at the same time. -/
theorem same_packed (b : Fin e) :
    (d.packed H a c b).Same (({d with policy := w} : Watch m e P Ω V).packed H
      {a with policy := p} c b) :=
  a.same_packed p c _ _ (d.same_background w H) b

theorem same_atLayer (b : Fin e) :
    ((watched d H a c).atLayer b).Same
      ((watched {d with policy := w} H {a with policy := p} c).atLayer b) :=
  d.same_packed w H a p c b

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles
