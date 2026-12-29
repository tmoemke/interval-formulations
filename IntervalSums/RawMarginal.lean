/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Padding
public import IntervalSums.ComparisonAverage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Raw marginals conditional on an adaptive comparison transcript

Keep a single raw observation fixed while reading the padded comparison
script. Summing out the complete transcript then gives the mass of the
observation before any comparisons. At each individual transcript, the
two marginal equations and support restrictions on any chosen pair of
observations still hold. All masses here are unnormalized.
-/
namespace IntervalSums.Flow.Transcript.Padding
open Finset Comparison Comparison.Adaptive
noncomputable section

variable {D A Q C I J : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
    {W : Table C} {zero : C} {U : Finset (Record D Q A)} {entry : Record D Q A → C}
    {f : (D → A) → D → Option Q} {dep : D → D → Prop} {time : D → ℕ}

/-- Conditioning on the slots carried by an edge commutes with keeping
a raw value fixed throughout the adaptive read. -/
theorem marginal (a0 : A) (hz : W.mass zero = 0) (hw : Allows W entry U)
    (hc : CausalRel dep f) (ht : ∀ i j, dep i j → time j < time i)
    (he : ∀ s x, record f s x ∈ family U)
    {s : Finset D} (hs : ClosedRel dep s) (x : D → A) :
    (∑ y ∈ completions s x, W.mass (pack a0 entry zero (record f univ y))) =
      W.mass (pack a0 entry zero (record f s x)) :=
  marginal_rel (table W) _ _ (allows a0 hz hw) hc ht he hs x

/-- Summing over the complete transcript recovers the original mass.
The entry map may include any fixed additional raw request. -/
theorem total (a0 : A) (hz : W.mass zero = 0) (hw : Allows W entry U)
    (hc : CausalRel dep f) (ht : ∀ i j, dep i j → time j < time i)
    (he : ∀ s x, record f s x ∈ family U) :
    (∑ x, W.mass (pack a0 entry zero (record f univ x))) = W.mass (entry (blank D Q A)) := by
  let x : D → A := fun _ => a0
  have hempty : record f ∅ x = blank D (Option Q) A := by funext j; simp [record,blank]
  have h := marginal a0 hz hw hc ht he (s := ∅) (by simp [ClosedRel]) x
  rw [hempty,pack_blank] at h
  simpa [completions] using h

/-- A raw observation can be forgotten before or after filling the
unused slots. -/
theorem sum_pack [Fintype I] (a0 : A) (hz : W.mass zero = 0)
    {e : I → Record D Q A → C}
    (hsum : ∀ u ∈ U, ∑ i, W.mass (e i u) = W.mass (entry u))
    {r : Record D (Option Q) A} (hr : r ∈ family U) :
    (∑ i, W.mass (pack a0 (e i) zero r)) = W.mass (pack a0 entry zero r) := by
  by_cases hv : valid a0 r
  · simpa only [pack,if_pos hv] using hsum _ (mem_family.mp hr)
  simp [pack,hv,hz]

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
/-- Every positive-mass transcript uses the ordinary entry on its
actual requests, including when all requests are skipped. -/
theorem positive {a0 : A} (hz : W.mass zero = 0) {r : Record D (Option Q) A}
    (hp : 0 < W.mass (pack a0 entry zero r)) :
    valid a0 r ∧ 0 < W.mass (entry (strip r)) := by
  unfold pack at hp
  split at hp
  · exact ⟨‹_›,hp⟩
  simp [hz] at hp

/-- A pair of raw requests can be imposed on any member of the
comparison family. No larger joint raw law is assumed. -/
structure PairLaw [Fintype I] [Fintype J] (W : Table C) (U : Finset (Record D Q A))
    (e : I → Record D Q A → C) (g : J → Record D Q A → C)
    (p : I → J → Record D Q A → C) : Prop where
  row : ∀ i, ∀ u ∈ U, ∑ j, W.mass (p i j u) = W.mass (e i u)
  col : ∀ j, ∀ u ∈ U, ∑ i, W.mass (p i j u) = W.mass (g j u)

theorem PairLaw.condition [Fintype I] [Fintype J] (a0 : A) (hz : W.mass zero = 0)
    {e : I → Record D Q A → C} {g : J → Record D Q A → C} {p : I → J → Record D Q A → C}
    (hpair : PairLaw W U e g p) {r : Record D (Option Q) A} (hr : r ∈ family U) :
    (∀ i, ∑ j, W.mass (pack a0 (p i j) zero r) = W.mass (pack a0 (e i) zero r)) ∧
    (∀ j, ∑ i, W.mass (pack a0 (p i j) zero r) = W.mass (pack a0 (g j) zero r)) :=
  ⟨fun i => sum_pack a0 hz (hpair.row i) hr,
   fun j => sum_pack (e := fun i => p i j) a0 hz (hpair.col j) hr⟩

variable {d n m L : ℕ} {hL : 0 < L}

/-- An ordered pair law remains an ordered coupling conditional on
each complete or partial transcript, even at zero mass. -/
def coupling (a0 : A) (hz : W.mass zero = 0)
    {e g : Number d → Record D Q A → C} {p : Number d → Number d → Record D Q A → C}
    (hpair : PairLaw W U e g p)
    (horder : ∀ i j, ∀ u ∈ U, 0 < W.mass (p i j u) → i ≤ j)
    {r : Record D (Option Q) A} (hr : r ∈ family U) :
    Coupling (fun i => W.mass (pack a0 (e i) zero r)) (fun j => W.mass (pack a0 (g j) zero r)) where
  joint i j := W.mass (pack a0 (p i j) zero r)
  pos _ _ := W.nonneg _
  order i j hp := horder i j _ (mem_family.mp hr) (positive hz hp).2
  left := (hpair.condition a0 hz hr).1
  right := (hpair.condition a0 hz hr).2

/-- Only the single-observation mass on the empty comparison request
must agree across seeds. The table, the dependency relation, and the
script are all allowed to vary. -/
theorem common (a0 : A) {B : Bins d m}
    {Z : ∀ t : Seed L hL, (D → A) → Comparison.Transcript B t n}
    {w : Fin n → Number d → ℝ}
    {W : Seed L hL → Table C} {zero : Seed L hL → C}
    {U : Seed L hL → Finset (Record D Q A)}
    {e : Seed L hL → Fin n → Number d → Record D Q A → C}
    {f : Seed L hL → (D → A) → D → Option Q}
    {dep : Seed L hL → D → D → Prop} {time : Seed L hL → D → ℕ}
    (hz : ∀ t, (W t).mass (zero t) = 0)
    (hw : ∀ t i y, Allows (W t) (e t i y) (U t))
    (hc : ∀ t, CausalRel (dep t) (f t)) (ht : ∀ t i j, dep t i j → time t j < time t i)
    (he : ∀ t s x, record (f t) s x ∈ family (U t))
    (hval : ∀ t x i y, (Z t x).w i y =
      (W t).mass (pack a0 (e t i y) (zero t) (record (f t) univ x)))
    (hsame : ∀ t i y, (W t).mass (e t i y (blank D Q A)) = w i y) :
    Comparison.Transcript.Common Z w := by
  intro t i y
  simp_rw [hval]
  exact (total a0 (hz t) (hw t i y) (hc t) (ht t) (he t)).trans (hsame t i y)

end
end IntervalSums.Flow.Transcript.Padding
