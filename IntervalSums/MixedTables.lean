/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedLayer
public import IntervalSums.MixedReport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Graphs for the finite and uniform branches of Theorem 17
-/

namespace IntervalSums.MixedService
open CutGraph CutPaths CutLocal CutParameters Service MixedTransfer CutCommonWord
noncomputable section

variable {V G I : Type} {n B : ℕ} (X : Input V G I n)

/-- q = 0 chooses the graph forbidding any failure. A slightly smaller
finite budget lets the two branches use the same resolution parameter. -/
def width (m n q : ℕ) (ε : ℝ) :=
  if q = 0 then CutUniform.bits n (height n) (2^resolution (ε/2))
  else bits m 1 (height n) (resolution (ε/2)) (((ε/2)/4)^q)

theorem width_bound {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (m n q : ℕ) :
    (width m n q ε : ℝ) ≤
      if q = 0 then (32/(ε/2)) * (height n + 1 : ℝ) * height n
      else (32/(ε/2)) * rankBound m 1 (height n) (resolution (ε/2)) q := by
  unfold width
  split
  · exact uniform_bits n (by positivity) (by linarith)
  · exact finite_bits m 1 (height n) q (by positivity) (by linarith)

abbrev Input.Expanded (B : ℕ) := CutPaths.Expanded X.Path Unit n B
abbrev Vert (V : Type) (n B : ℕ) := MixedLayer.Vertex (V × CutLocal.State Unit n B) n

def Input.reports (B q : ℕ) (ε : ℝ) (T : Tables Unit I) :
    Graph (Vert V n B) (Letter G n B) (Letter G n B) :=
  MixedLayer.graph (if q = 0 then (X.base ε).passing B T else (X.base ε).expand B)

theorem Input.accepts_iff (q : ℕ) (ε : ℝ) (T : Tables Unit I)
    (es : List (Letter G n B)) :
    Accepts (X.reports B q ε T) es ↔ ∃ x : X.Expanded B,
      (q = 0 → ∀ i, (X.machine ε).bad T x i = 0) ∧ List.ofFn (X.letters ε x) = es := by
  unfold reports
  rw [MixedLayer.accepts]
  split
  next hq =>
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,rfl⟩ := ((X.base ε).passing_iff B T z).mp hz
      exact ⟨x.val,fun _ => x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨transition (X.machine ε) (X.base ε).arc x,?_,rfl⟩
      exact ((X.base ε).passing_iff B T _).mpr ⟨⟨x,hx hq⟩,rfl⟩
  next hq =>
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,rfl⟩ := ((X.base ε).legal_iff B z).mp hz
      exact ⟨x,fun h => (hq h).elim,rfl⟩
    · rintro ⟨x,_,rfl⟩
      exact ⟨_,(X.base ε).legal_transition x,rfl⟩

variable [Fintype I]

structure Input.Good (B q : ℕ) (ε : ℝ) (μ : I → ℝ) (T : Tables Unit I) : Prop where
  size : ∀ c j, (T c j).length = 2^B
  lift : ∀ y : X.Path, ∃ x : X.Expanded B, x.1 = y ∧
    (q = 0 → ∀ i, (X.machine ε).bad T x i = 0) ∧
    (∑ i, μ i * (X.machine ε).bad T x i) ≤ budget ε q

theorem Input.tables {ε : ℝ} (hε : 0 < ε) (q : ℕ) {μ : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) :
    ∃ T, X.Good (width (Fintype.card I) n q ε) q ε μ T := by
  unfold width
  split
  next hq =>
    obtain ⟨T,ht,hl⟩ := (X.machine ε).uniform_tables
    refine ⟨T,ht,fun y => ?_⟩
    obtain ⟨x,hx⟩ := hl y
    refine ⟨x.val,hx,fun _ => x.property,?_⟩
    simp [x.property,budget,hq]
  next hq =>
    haveI : Nonempty I := by
      by_contra! h
      simp at hs
    obtain ⟨T,ht,hl⟩ := (X.machine ε).extend μ hμ
      (show 0 < ((ε/2)/4)^q by positivity)
    rw [Fintype.card_unit] at ht hl
    refine ⟨T,ht,fun y => ?_⟩
    obtain ⟨x,hx,ha⟩ := hl y
    refine ⟨x,hx,fun h => (hq h).elim,?_⟩
    apply ha.trans
    rw [hs,mul_one,budget,if_neg hq]
    exact pow_le_pow_left₀ (by positivity) (by linarith) q

theorem card_vert [Fintype V] :
    Fintype.card (Vert V n B) = (n+2) * (Fintype.card V * ((n+1)*2^B) * 2) := by
  unfold Vert
  rw [MixedLayer.card,Fintype.card_prod,card_state,Fintype.card_unit,pow_one]

theorem card_letter [Fintype G] :
    Fintype.card (Letter G n B) = (n+1) * (Fintype.card G * ((n+1)*2^B)^2) := by
  unfold Letter
  rw [Fintype.card_prod,Fintype.card_fin,card_edge,Fintype.card_unit,pow_one]


end
end IntervalSums.MixedService
