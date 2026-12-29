/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandRisk
public import IntervalSums.BandHonest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Raw marginals for one source with several cells

Each pivot has one raw marginal. Numerical order is required only for
pairs in the same cell, since a new cell may restart its numbering.
Restricting to any enumeration of one cell preserves the original
entries and the complete comparison record.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests Adaptive Flow.Transcript
noncomputable section

variable {m d U a b s n : ℕ} {hU : 0 < U} {C Z : Type} {x : Requests}
    {t : Seed U hU} {cell : Fin x.size → Z}

structure SourceRaw (C : Type) (x : Requests) (s b d : ℕ) (t : Seed U hU)
    {Z : Type} (cell : Fin x.size → Z) where
  W : Flow.Table C
  zero : C
  hz : W.mass zero = 0
  single : Fin x.size → Number d → Budget.Entry x.size (walks s b) (steps U) → C
  pair : Fin x.size → Fin x.size → Number d → Number d → Budget.Entry x.size (walks s b) (steps U) → C
  legal : ∀ i y, Allows W (single i y) (available x s b U)
  law : ∀ i j, x.leftOf i j → cell i = cell j → Padding.PairLaw W (available x s b U)
    (single i) (single j) (pair i j)
  order : ∀ i j, x.leftOf i j → cell i = cell j → ∀ y v, ∀ r ∈ available x s b U,
    0 < W.mass (pair i j y v r) → y ≤ v
  agrees : ∀ i y, ∀ r ∈ available x s b U, 0 < W.mass (single i y r) →
    ∀ l u q v, r ((i,l),u) = some (q,v) → v = truthful t y q

namespace SourceRaw

variable (L : SourceRaw C x s b d t cell)

def group (e : Fin n ↪ Fin x.size) (c : Z) (he : ∀ i, cell (e i) = c) :
    GroupRaw C x s b d t e where
  W := L.W
  zero := L.zero
  hz := L.hz
  single i := L.single (e i)
  pair i j := L.pair (e i) (e j)
  legal i := L.legal (e i)
  law i j h := L.law (e i) (e j) h ((he i).trans (he j).symm)
  order i j h := L.order (e i) (e j) h ((he i).trans (he j).symm)
  agrees i := L.agrees (e i)

def mass (p : Fin x.size → Rule d) (F : Scale x m a b s) {K : Finset (Fin x.size)}
    (hk : K.card ≤ s) (z : Replies x.size (walks s b) U) (i : Fin x.size) (y : Number d) :=
  L.W.mass (Padding.pack 0 (L.single i y) L.zero (observed p t F hk z))

theorem group_weight (e : Fin n ↪ Fin x.size) (c : Z) (he : ∀ i, cell (e i) = c)
    (p : Fin x.size → Rule d) (F : Scale x m a b s) {K : Finset (Fin x.size)}
    (hk : K.card ≤ s) (z : Replies x.size (walks s b) U) (i : Fin n) :
    weight p F hk (L.group e c he) z i = L.mass p F hk z (e i) := rfl

end SourceRaw

namespace Honest
variable {Ω : Type} [Fintype Ω] {D : Finset (Fin x.size) → Type}
    (H : Honest Ω x s D) (b : ℕ) (t : Seed U hU) (y : Ω → Fin x.size → Number d)
    {K : Finset (Fin x.size)} (u : D K) (cell : Fin x.size → Z)
    (ho : ∀ ω, H.holds K u ω → ∀ i j, x.leftOf i j → cell i = cell j → y ω i ≤ y ω j)

/-- Coherent samples need only be ordered within each cell of the
specified descriptor. -/
def sourceRaw : SourceRaw (Ω → Prop) x s b d t cell where
  W := H.table
  zero _ := False
  hz := H.zero
  single i v := accepts (responses x s b t y) (fun ω => H.holds K u ω ∧ y ω i = v)
  pair i j v w := accepts (responses x s b t y)
    (fun ω => H.holds K u ω ∧ y ω i = v ∧ y ω j = w)
  legal _ _ := H.allows _ _ _
  law i j _ _ := by
    constructor
    · intro v r _
      apply H.table.marginal
      intro ω
      refine ⟨y ω j,fun w => ?_⟩
      exact ⟨fun ⟨⟨he,hv,hw⟩,ha⟩ => ⟨⟨⟨he,hv⟩,ha⟩,hw.symm⟩,
        fun ⟨⟨⟨he,hv⟩,ha⟩,hw⟩ => ⟨⟨he,hv,hw.symm⟩,ha⟩⟩
    intro w r _
    apply H.table.marginal
    intro ω
    refine ⟨y ω i,fun v => ?_⟩
    exact ⟨fun ⟨⟨he,hv,hw⟩,ha⟩ => ⟨⟨⟨he,hw⟩,ha⟩,hv.symm⟩,
      fun ⟨⟨⟨he,hw⟩,ha⟩,hv⟩ => ⟨⟨he,hv.symm,hw⟩,ha⟩⟩
  order i j hij hc v w r _ hp := by
    obtain ⟨ω,⟨he,hv,hw⟩,_⟩ := H.witness hp
    rw [← hv,← hw]
    exact ho ω he i j hij hc
  agrees i v r _ hp l j q a ha := by
    obtain ⟨ω,⟨_,hv⟩,hf⟩ := H.witness hp
    rw [← hv]
    exact hf ((i,l),j) q a ha

theorem sourceRaw_group (e : Fin n ↪ Fin x.size) (c : Z) (he : ∀ i, cell (e i) = c) :
    (H.sourceRaw b t y u cell ho).group e c he =
      H.group b t y u e (fun ω h i j hij => ho ω h _ _ hij ((he i).trans (he j).symm)) := rfl

end Honest
end
end IntervalSums.Comparison.Pivot.Band
