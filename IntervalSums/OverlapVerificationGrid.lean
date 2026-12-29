/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OverlapVerification

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A verifier and a target grid on the same physical edge

An observation uses its own allocation and no grid slots. A second
occurrence may use a different allocation to read the target lists.
The full observation predicts all labels of those lists at the same seed.
The verification can also descend to any retained subset in either child.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {a P k : ℕ} (B C : Allocation a) (H : PhysicalHeader)
    {K J : Finset (Fin (perfect a).size)}

abbrev Verification (P k : ℕ) (K : Finset (Fin (perfect a).size)) :=
  EdgeTrace a (D P k) H.d H.f (U P k) B.selected B.excess H.c K

def verificationRow (hk : K.card ≤ B.selected) (v : Verification B H P k K) :
    B.PhysicalRow P k H :=
  ⟨⟨K,hk⟩,v.1,⟨_,Stable.trim_visible v.2.property⟩⟩

theorem verificationRow_injective (hk : K.card ≤ B.selected) :
    Function.Injective (verificationRow (P := P) (k := k) B H hk) := by
  intro v w h
  have he := eq_of_heq (Sigma.mk.inj h).2
  have hf := congrArg Prod.fst he
  refine Prod.ext hf (Subtype.ext ?_)
  have hr := congrArg (fun x => x.2.val) he
  change Stable.trim (Comparison.Pivot.walks B.selected B.excess) v.2.val =
    Stable.trim (Comparison.Pivot.walks B.selected B.excess) w.2.val at hr
  have hh := congrArg Stable.extend hr
  rwa [(Stable.mem_visible.mp v.2.property).2.1.extend_trim,
    (Stable.mem_visible.mp w.2.property).2.1.extend_trim] at hh

theorem verification_card (hk : K.card ≤ B.selected) :
    Nat.card (Verification B H P k K) ≤ 2^(4 * B.envelope P k) := by
  obtain ⟨hf,hc⟩ := physical_row_bound B P k H.d H.f H.c
  exact (Nat.card_le_card_of_injective _ (verificationRow_injective B H hk)).trans hc

variable {Ω : Type} {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) (D P k) a H.d H.f (perfect a).size (g ω) H.c)
    (hz : ∀ ω, Monotone (z ω))
    (seed : Seed (U P k) (pos_U P k))
    {R : Type} [Fintype R] (α u : R → ℝ)
    (hb : 0 < B.selected) (hk : K.card ≤ B.selected)
    (hc : 0 < C.selected) (hj : J.card ≤ C.selected)

def inspect (v : Verification B H P k K) :=
  active B H W hz seed hb (traceObservation α u seed (perfect_scale B hb) hk v) hk α u

def inspectOnly (v : Verification B H P k K) :
    Input (inspect B H W hz seed α u hb hk v).R.ord
      (inspect B H W hz seed α u hb hk v).R.allows :=
  observed B H W hz seed hb (traceObservation α u seed (perfect_scale B hb) hk v) hk α u

theorem inspect_weight (v : Verification B H P k K) (ω : Ω) :
    (inspect B H W hz seed α u hb hk v).weight ω =
      if (W ω).edgeTrace (hz ω) α u seed (perfect_scale B hb) hk = v then 1 else 0 :=
  (W ω).trace_weight (hz ω) α u seed (perfect_scale B hb) hk v

theorem inspect_sum (ω : Ω) :
    ∑ v : Verification B H P k K, (inspect B H W hz seed α u hb hk v).weight ω = 1 :=
  (W ω).trace_sum (hz ω) α u seed (perfect_scale B hb) hk

theorem inspect_child (sub : K ⊆ J) (v : Verification C H P k J)
    (w : Verification B H P k K) (ω : Ω)
    (hv : (inspect C H W hz seed α u hc hj v).weight ω ≠ 0) :
    (inspect B H W hz seed α u hb hk w).weight ω =
      if EdgeTrace.Child sub v w then 1 else 0 :=
  (W ω).trace_child_weight (hz ω) α u seed (perfect_scale B hb)
    (perfect_scale C hc) hk hj sub v w hv

/-- This identity holds for any other physical allocation C. In particular
the target does not have to reserve room for the original verification. -/
theorem inspect_full (hfull : (univ : Finset (Fin (perfect a).size)).card ≤ B.selected)
    (v : Verification B H P k univ) (ω : Ω)
    (hv : (inspect B H W hz seed α u hb hfull v).weight ω ≠ 0) :
    (active C H W hz seed hc (keepAll C H) (by simp) α u).value ω = v.proxyAt α u seed := by
  rw [inspect_weight] at hv
  have he : (W ω).edgeTrace (hz ω) α u seed (perfect_scale B hb) hfull = v := by
    by_contra hn
    exact hv (if_neg hn)
  rw [← he]
  exact funext fun i => ((W ω).trace_proxy (hz ω) α u seed (perfect_scale B hb)
    hfull i ((perfect a).subset_kept univ (mem_univ i))).symm

theorem inspect_grid {q t l : ℕ}
    (hfull : (univ : Finset (Fin (perfect a).size)).card ≤ B.selected)
    (v : Verification B H P k univ) (ω : Ω)
    (hv : (inspect B H W hz seed α u hb hfull v).weight ω ≠ 0)
    (G : Grid a q l) (cut : Lists q t l → ℝ)
    (hs : (∅ : Finset (Fin (perfect a).size)).card +
      min (q / 2^l) (capacity q t l) ≤ C.selected) :
    (physicalLists C H W hz seed hc (keepAll C H) (by simp) α u G cut hs).tests.labelOf
      ((active C H W hz seed hc (keepAll C H) (by simp) α u).value ω) =
      (G.tests cut).labelOf (v.proxyAt α u seed) := by
  rw [inspect_full B C H W hz seed α u hb hc hfull v ω hv]
  rfl

/-- A joint test using the start record, a child on either branch, and
any target cuts. This equality is unconditional, even when the start
observation has zero mass. -/
theorem inspect_overlap {q t l : ℕ} (T : Allocation a) (ht : 0 < T.selected)
    (hfull : (univ : Finset (Fin (perfect a).size)).card ≤ B.selected)
    (v : Verification B H P k univ) (w : Verification C H P k J) (ω : Ω)
    (G : Grid a q l) (cut : Lists q t l → ℝ)
    (hs : (∅ : Finset (Fin (perfect a).size)).card +
      min (q / 2^l) (capacity q t l) ≤ T.selected)
    (f : Label (fun _ : Lists q t l => q / 2^l) → ℝ) :
    (inspect B H W hz seed α u hb hfull v).weight ω *
      (inspect C H W hz seed α u hc hj w).weight ω *
      f ((physicalLists T H W hz seed ht (keepAll T H) (by simp) α u G cut hs).tests.labelOf
        ((active T H W hz seed ht (keepAll T H) (by simp) α u).value ω)) =
    (inspect B H W hz seed α u hb hfull v).weight ω *
      (if EdgeTrace.Child (subset_univ J) v w then 1 else 0) *
      f ((G.tests cut).labelOf (v.proxyAt α u seed)) := by
  by_cases hv : (inspect B H W hz seed α u hb hfull v).weight ω = 0
  · simp only [hv,zero_mul]
  rw [inspect_child C B H W hz seed α u hc hj hb hfull (subset_univ J) v w ω hv,
    inspect_grid B T H W hz seed α u hb ht hfull v ω hv G cut hs]

end
end IntervalSums.Upper.NamedKey.GridFit
