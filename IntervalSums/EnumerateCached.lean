/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalTime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reusing the prepared scale table

Pass the sorted scale table explicitly to the closures for contributions,
levels and sizes. The executable calls the metered preprocessing once.
The returned word and the operation allowance agree with the arithmetic
specification.
-/
namespace IntervalSums.Enumerate.Data

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 16384

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
    {P : Instance n A S I Z} (d : Data P) (ε : ℚ) (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : Input S) (a : Input A)
    (w : Z → ℚ) (c : Fin n → A → ℚ)
    [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

private def fromTable (T : Scale.Rational.Table) (hT : T = d.table ε q) :
    Levels I T.height where
  scale i := T.scale (d.scale i)
  height i := T.level (d.scale i)
  height_le := by
    subst T
    exact (d.prepared ε q hn he he').L.height_le
  pos := by
    subst T
    exact (d.prepared ε q hn he he').L.pos
  upper := by
    subst T
    exact (d.prepared ε q hn he he').L.upper
  lower := by
    subst T
    exact (d.prepared ε q hn he he').L.lower

private def cachedPrices (T : Scale.Rational.Table) (hT : T = d.table ε q) :
    PriceData P (d.fromTable ε q hn he he' T hT) (fun z => w z) where
  level z := T.level (d.scale (d.index z))
  cuts := d.cuts
  weight := w
  scale z := T.scale (d.scale (d.index z))
  score := d.score
  level_eq := by
    subst T
    exact (d.prices ε q hn he he' w).level_eq
  cuts_eq := d.cuts_eq
  weight_eq := rfl
  scale_eq := by
    subst T
    exact (d.prices ε q hn he he' w).scale_eq
  score_eq := d.score_eq

private def runTable (T : Scale.Rational.Table) (hT : T = d.table ε q) :
    Option (List A) × ℕ :=
  let v := Local.solve (d.cachedPrices ε q hn he he' w T hT)
    (fun i a => T.unit (d.contribution i a)) (ε/2/8) (depth ε) (bits_pos he he') s a c
  (v.1,Counted.arithmetic q.data.length (depth ε) (Fintype.card Z) v.2 Local.visitOps)

private theorem runTable_eq (T : Scale.Rational.Table) (hT : T = d.table ε q) :
    d.runTable ε q hn he he' s a w c T hT = d.measured ε q hn he he' s a w c := by
  subst T
  rfl

def cached : Option (List A) × ℕ :=
  let u := Counted.start n ε (q.data.map d.scale)
  d.runTable ε q hn he he' s a w c u.1 (Counted.start_spec ..).1

theorem cached_eq :
    d.cached ε q hn he he' s a w c = d.measured ε q hn he he' s a w c :=
  runTable_eq ..

local notation "out" => d.cached ε q hn he he' s a w c
local notation "N₁" => length n s.data.length a.data.length q.data.length (Fintype.card Z)
local notation "wc" => (fun z => (w z : ℝ))
local notation "cc" => (fun i a => (c i a : ℝ))

theorem cached_time :
    ((out).1.elim (¬ ∃ x, P.Accepted x) (fun letters => ∃ x, letters = List.ofFn x ∧
      P.Accepted x ∧ ∀ y, P.Accepted y → P.payoff cc wc y - ε * mass wc ≤ P.payoff cc wc x)) ∧
    ((out).2 : ℝ) ≤ (2:ℝ)^((165388*2^20*(8250:ℝ))/(ε:ℝ)) * (N₁:ℝ)^8250 := by
  rw [d.cached_eq]
  exact d.arithmetic_time ε q hn he he' s a w c

end IntervalSums.Enumerate.Data
