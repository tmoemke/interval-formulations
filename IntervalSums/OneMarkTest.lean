/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StableLaw
public import IntervalSums.SparseVerifier
public import IntervalSums.SourceTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a full-source disagreement with one raw mark and one pivot path

Fix a full coarse descriptor. On conditioning on a single raw answer
the probe equations still hold. Sum out every pivot outside the path
of the mark, then reindex the remaining transcript by the one-mark
budget. The coefficients in the resulting expression can be computed
from the restricted descriptor alone.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
  Anchor Subdivision Subdivision.Witness
noncomputable section

namespace SourceRaw

variable {d U s b : ℕ} {hU : 0 < U} {x : Requests} {C Z : Type}
    {t : Seed U hU} {cell : Fin x.size → Z}
    (L : SourceRaw C x s b d t cell) (i : Fin x.size) (y : Number d)

def atNumber : Rows C x s b U (fun _ => Unit) where
  W := L.W
  zero := L.zero
  hz := L.hz
  forget _ _ := ()
  entry _ _ := L.single i y
  legal _ _ _ r hr j hj q h :=
    L.legal i y r (mem_filter.mp hr).1 j hj q (fun v => (mem_filter.mp (h v)).1)
  drop := by
    intro K J sub hj u r _ _
    simp

end SourceRaw

namespace Full

variable {a D d f U : ℕ} {hU : 0 < U} {c : Anchor.Cell} {C I : Type} [Fintype I]
    (u : Full a D d f c) (α r : I → ℝ) (L : Tables u C U hU) (t : Seed U hU)

def limited (K : Finset (Fin (perfect a).size)) (_ : Unit) :=
  policy α r a D d f c K
    ((profile a D d f c).forget (admitPaths a D d f c) (subset_univ K) u)

theorem limited_at (K : Finset (Fin (perfect a).size)) (j : Fin (perfect a).size)
    (hj : j ∈ (perfect a).kept K) :
    limited u α r K () j = policy α r a D d f c univ u j :=
  let G := profile a D d f c
  congrArg (G.rule (G.charges α r) (fun _ => r))
    (G.name_forget (admitPaths a D d f c) (subset_univ K) u j hj).symm

theorem limited_local (i : Fin (perfect a).size) (y : Number d) :
    Local ((L t).atNumber i y) (limited u α r) := by
  intro K J sub _ v j hj
  exact (limited_at u α r J j ((perfect a).kept_mono sub hj)).trans
    (limited_at u α r K j hj).symm

def event (i : I) (j : Fin (perfect a).size) (y : Number d) (v : Fin (perfect a).size → ℝ) :=
  if rawPosition u j y ≤ r i ↔ v j ≤ r i then (0 : ℝ) else 1

omit [Fintype I] in
theorem event_local (i : I) (j : Fin (perfect a).size) (y : Number d) (v w)
    (he : ∀ l ∈ ({j} : Finset _), v l = w l) :
    event u r i j y v = event u r i j y w := by
  rw [event,event,he _ (mem_singleton_self j)]

def conditional (i : I) (j : Fin (perfect a).size) (y : Number d)
    (K : Finset (Fin (perfect a).size)) :=
  (measures ((L t).atNumber j y) t (full_scale a) (limited u α r) K ()).avg (event u r i j y)

theorem conditional_single (i : I) (j : Fin (perfect a).size) (y : Number d) :
    conditional u α r L t i j y univ = conditional u α r L t i j y {j} := by
  have he := deletion _ t (full_scale a) _ (limited_local u α r L t j y)
    (subset_univ {j}) (full_cap a) () _ (event_local u r i j y)
  simpa [conditional,SourceRaw.atNumber,sum_filter] using he

theorem conditional_sum (i : I) (j : Fin (perfect a).size) :
    testMass u α r L t i (markNo a j) = ∑ y, conditional u α r L t i j y {j} := by
  simp_rw [← conditional_single]
  rw [at_mark]
  unfold atPivot
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [conditional,measures,FiberLaw.outcomes,Law.avg,wt,dif_pos (full_cap a)]
  refine sum_congr rfl fun z _ => ?_
  change (if rawPosition u j y ≤ r i ↔ proxyPosition u α r t z j ≤ r i then 0 else
        (L t).mass (policy α r a D d f c univ u) (full_scale a) (full_cap a) z j y) =
      (L t).mass (policy α r a D d f c univ u) (full_scale a) (full_cap a) z j y *
        (if rawPosition u j y ≤ r i ↔ proxyPosition u α r t z j ≤ r i then 0 else 1)
  split <;> simp

open CrossBudget

/-- All access to the full table is through the weights of records with
one raw number. The sum uses just the one-mark comparison budget. -/
theorem one_mark (i : I) (j : Fin (perfect a).size) :
    testMass u α r L t i (markNo a j) =
      ∑ y, ∑ z ∈ good t (one_mark_scale a) (K := {j}) (by simp) (limited u α r {j} ()),
        (L t).W.mass ((L t).single j y (Stable.trim (walks (2^a) 0)
          (stableRecord t (one_mark_scale a) (K := {j}) (by simp) (limited u α r {j} ()) z))) *
        event u r i j y (proxy (perfect a) (limited u α r {j} ()) t (perfect a).size z) := by
  rw [conditional_sum]
  exact sum_congr rfl fun y _ => reindex t (one_mark_scale a) (full_scale a)
    (K := {j}) (by simp) ((card_le_card (subset_univ _)).trans (full_cap a)) ((L t).atNumber j y) (limited u α r)
    () _ (event_local u r i j y)

/-- Every queried record fits the one-mark budget and the original
source table, before the objective-dependent coefficients are used. -/
theorem path_records (j : Fin (perfect a).size)
    (z : Replies (perfect a).size (walks 1 a) U) :
    let R := stableRecord t (one_mark_scale a) (K := {j}) (by simp) (limited u α r {j} ()) z
    R ∈ Stable.visible (perfect a) 1 a U {j} ∧
    Stable.trim (walks (2^a) 0) R ∈ Band.visible (perfect a) (2^a) 0 U {j} :=
  ⟨stable_visible .., trim_record t (one_mark_scale a) (full_scale a)
    (K := {j}) (by simp) ((card_le_card (subset_univ _)).trans (full_cap a)) _ z⟩

end Full
end
end IntervalSums.Comparison.Pivot.Band
