/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandEncoding
public import IntervalSums.SparseSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting the actual descriptor and probe records of one source

The injection stores the selection, pruned paths, flags and offsets
together with the sparse probe record. It uses no field for the number
of possible cell names, which may depend on the input length.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells.Naming
open Classical Finset Anchor Search Requests Upper
noncomputable section

variable {Z : Type} {m d a P k : ℕ} {G : Cells Z m d} (N : G.Naming (D P k))
    {x : Requests} (B : Allocation a)

def Row (x : Requests) :=
  Σ K : {K : Finset (Fin x.size) // K.card ≤ B.selected},
    N.Data a K.val × ↥(Band.visible x B.selected B.excess (U P k) K.val)

variable (F : Scale x m a B.excess B.selected)

include F in
theorem room : x.size < 2^a :=
  (pivots_le x).trans (Nat.pow_le_pow_right (by decide : 0 < 2) F.height)

def encodeRow (r : N.Row B x) : B.Messages P k x.size :=
  (⟨⟨(x.kept r.1.val).card, Nat.lt_succ_of_le
        (x.kept_bound _ F.height r.1.property F.pos F.enough)⟩,
      N.code a (room B F) r.2.1⟩,⟨r.2.2.val,(mem_filter.mp r.2.2.property).1⟩)

theorem encodeRow_injective : Function.Injective (N.encodeRow B F) := by
  rintro ⟨⟨K,hk⟩,u,r⟩ ⟨⟨J,hj⟩,v,y⟩ e
  have he := Sigma.mk.inj (congrArg Prod.fst e)
  have hc : (x.kept K).card = (x.kept J).card := congrArg Fin.val he.1
  have ee : HEq (N.code a (room B F) u) (N.code a (room B F) v) := he.2
  obtain rfl := N.request_eq a (room B F) hc ee
  obtain rfl := N.injective a (room B F) (eq_of_heq ee)
  have hr : r.val = y.val := congrArg (fun z : B.Messages P k x.size => z.2.val) e
  rw [Subtype.ext hr]

include F in
theorem row_bound : Finite (N.Row B x) ∧
    Nat.card (N.Row B x) ≤ 2^(4*B.envelope P k) := by
  letI := B.messages_finite P k x.size
  exact ⟨Finite.of_injective _ (N.encodeRow_injective B F),
    (Nat.card_le_card_of_injective _ (N.encodeRow_injective B F)).trans
      (B.messages_card P k (room B F).le)⟩

end
end IntervalSums.Comparison.Pivot.Band.Cells.Naming
