/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockSupply

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choose the verification requests from the current tuple and short codes

An upward or returning row keeps the full verification. Below the
source, the route gives the relative depth. The remembered turns
then determine exactly the pending thresholds. The predicates used to
select these rows make no reference to a word, shift or objective.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
open Classical PatternRoles GridFit Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096

variable {m e L n P : ℕ} {B Ω : Type} (turn : B → Fin (2^L)) (u : ℕ) (b : B)

def fits (k : Fin (Full.cap m)) : Option (Fin (m+1)) → Prop
  | none => True
  | some i => i.val ≤ m-k.val/2

def scopeAt (k : Fin (Full.cap m)) : ∀ i, fits k i → Origin.Scope k
  | none, _ => Origin.full k
  | some i, h => Origin.route (h := u+i.val) (e := u) turn b
      (by rw [Nat.add_sub_cancel_left]; exact h)

theorem at_level (k : Fin (Full.cap m)) (i : Option (Fin (m+1))) (h : fits k i) :
    (scopeAt turn u b k i h).level = i := by
  cases i with
  | none => rfl
  | some i => exact congrArg some (Fin.ext (Nat.add_sub_cancel_left u i.val))

variable (W : ShortHeader.Family n m P (width e m))

def enabled (j : Fin e × Route m) :=
  fits j.2.1 (Route.level j.2) ∧
  (W (position j.1 (Route.source j.2)) (Route.source j.2).1).isSome

def routes (c : Fin 16 ↪ Fin e) : Routing m e where
  cells := c
  Y := {j : Fin e × Route m // enabled W j}
  slot := ⟨Subtype.val,Subtype.val_injective⟩
  scope j := scopeAt turn u b j.val.2.1 (Route.level j.val.2) j.property.1
  level j := at_level turn u b j.val.2.1 (Route.level j.val.2) j.property.1

theorem enabled_iff (d : Placement n m e Ω) (ω : Ω) (hw : W = d.choose P ω)
    (j : Fin e × Route m) :
    enabled W j ↔ fits j.2.1 (Route.level j.2) ∧
      (d.block ω j.1 (Route.source j.2)).isSome := by
  rw [enabled,hw,choose]
  refine and_congr_right fun _ => ?_
  have he := pack_empty (fun b i => d.coord b i (d.ref b i)) (d.entry ω) P j.1 (Route.source j.2)
  rw [Option.isSome_iff_ne_none,ne_eq,EndpointMode.encode_empty,he,entry,Option.map_eq_none_iff,Option.isSome_iff_ne_none]

theorem nested {k : Fin (Full.cap m)} {i i' : Fin (m+1)} (hi : i'.val = i.val+1)
    (h : fits k (some i)) (h' : fits k (some i')) {b' : B} {bit : Bool}
    (ht : turn b' = Turns.descend (turn b) bit) :
    (scopeAt turn u b' k (some i') h').K ⊆
      (scopeAt turn (u+1) b k (some i) h).K := by
  change MarkRoute.verificationSet turn (u+i'.val) (m-k.val/2) u b' ⊆
    MarkRoute.verificationSet turn (u+1+i.val) (m-k.val/2) (u+1) b
  rw [show u+1+i.val = u+i'.val by omega]
  exact MarkRoute.verification_subset _ _ _ (by omega) ht

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
