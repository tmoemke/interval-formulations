/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalReduction
public import IntervalSums.RationalFee
public import IntervalSums.EnumerateBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational input to the dynamic program

The real instance is the specification. Scores may be arbitrary outside
the unit square. No extension algorithm or division oracle is needed.
-/
namespace IntervalSums.Enumerate
open Scale.Rational

variable {n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}

structure Data (P : Instance n A S I Z) where
  contribution : Fin n → A → ℚ
  scale : I → ℚ
  index : Z → I
  cuts : Fin 3 → Z → ℕ
  score : Z → ℚ → ℚ → ℚ
  contribution_eq : ∀ i a, (contribution i a : ℝ) = P.contribution i a
  scale_eq : ∀ i, (scale i : ℝ) = (P.query i).scale
  index_eq : ∀ z, index z = (P.addr z).index
  cuts_eq : cuts = Rounding.cuts P
  score_eq : ∀ z x y, x ∈ Set.Icc (0:ℚ) 1 → y ∈ Set.Icc (0:ℚ) 1 →
    (score z x y : ℝ) = (P.addr z).score.eval x y

def bits (ε : ℚ) := Nat.clog 2 ⌈16/(ε/2)⌉₊
def depth (ε : ℚ) := Nat.clog 2 ⌈2^19 / ε⌉₊

theorem bits_eq (ε : ℚ) : bits ε = Scale.digits ((ε:ℝ)/2) := by
  unfold bits Scale.digits
  rw [← ceil_cast]
  push_cast
  rfl

theorem depth_eq (ε : ℚ) : depth ε = Optimization.exponent ε := by
  unfold depth Optimization.exponent
  rw [← ceil_cast]
  push_cast
  rfl

theorem bits_pos {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1) : 0 < bits ε := by
  rw [bits_eq]
  have h : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  exact Scale.digits_pos (by positivity) (by linarith)

namespace Data
variable (d : Data P) (ε : ℚ) (q : Input I)

def table := prepare n (ε/2) (q.data.map d.scale)

def units (i : Fin n) (a : A) := (d.table ε q).unit (d.contribution i a)
def sizes (i : I) := (d.table ε q).scale (d.scale i)
def heights (i : I) := (d.table ε q).level (d.scale i)

variable [Fintype I] [Nonempty I]

theorem reduce (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ U : Scale.Reduction n (Scale.scales P) ((ε:ℝ)/2),
      (d.table ε q).height = U.H ∧ d.units ε q = Ordinary.integerTable P U ∧
      (∀ i, (d.sizes ε q i : ℝ) = (Scale.levels P U).scale i) ∧
      (∀ i, d.heights ε q i = (Scale.levels P U).height i) := by
  obtain ⟨V,hV⟩ := for_instance P hn (show 0 < ε/2 by positivity)
    (by linarith) d.scale d.scale_eq q.data q.complete
  have hc : ((ε/2 : ℚ):ℝ) = (ε:ℝ)/2 := by push_cast; rfl
  rw [← hc]
  refine ⟨V,hV.height,?_,?_,?_⟩
  · funext i a
    rw [units,table,hV.unit,d.contribution_eq]
    rfl
  · intro i
    rw [sizes,table,hV.scale,d.scale_eq]
    rfl
  · intro i
    rw [heights,table,hV.level,d.scale_eq]
    rfl

end Data
end IntervalSums.Enumerate

