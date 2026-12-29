/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedCommon
public import IntervalSums.MachineCommonData
public import IntervalSums.MachineRatPTNat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The binary interface between the report graph and the pivot rules -/
namespace IntervalSums.MixedPivot
open MixedService Machine CutPaths
noncomputable section

variable {V G I : Type} {n B : ℕ} {X : Input V G I n} {ε : ℝ} {μ : I → ℝ}
    {T : Tables Unit I}

/-- The request names are the same in the interval list and in the
arc scores. The order of the scores within an arc is immaterial. -/
structure Data (X : Input V G I n) [Fintype I] (B : ℕ) (ε : ℝ)
    (T : Tables Unit I) (μ : I → ℝ) where
  requests : Enumerate.Input I
  name : I → Tape
  arc : G → Tape
  ni : Function.Injective name
  ai : Function.Injective arc
  weight : I → ℚ
  charge : Letter G n B → ℚ
  report : I → Letter G n B → ℚ
  hw : ∀ i, (weight i : ℝ) = μ i
  hc : ∀ e, (charge e : ℝ) = X.readPrice ε T μ e
  hr : ∀ i e, X.a i < e.1.val → e.1.val ≤ X.b i →
    (report i e : ℝ) = X.report ε T i e

variable [Fintype I] (M : Data X B ε T μ)

def Data.score (e : Letter G n B) :=
  table (fun i => Frame.encode (M.name i) (ratField (M.report i e))) M.requests.data

def Data.letter (key : Letter G n B → Tape) (e : Letter G n B) :=
  Frame.encode (key e) (Frame.encode (field e.1.val) (Frame.encode (M.arc e.2.1)
    (Frame.encode [X.opening e.2.1] (Frame.encode (ratField (M.charge e)) (M.score e)))))

def Data.ask (i : I) :=
  Frame.encode (M.name i) (Frame.encode (field (X.a i)) (Frame.encode (field (X.b i))
    (ratField (M.weight i))))

def ordered (I : Type) [Fintype I] := (Finset.univ : Finset I).toList

def Data.input (key : Letter G n B → Tape) (es : List (Letter G n B)) :=
  Frame.encode (table M.ask (ordered I)) (table (M.letter key) es)

end
end IntervalSums.MixedPivot
