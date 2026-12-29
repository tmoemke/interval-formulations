/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutJoint
public import IntervalSums.CutLongest
public import IntervalSums.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Corollary 16 for a prescribed signed objective

Use the estimated vector score less the price of all failed tests as
part of the arc reward in the scalar dynamic program. The returned tree
encodes an expanded legal path, including the original arc at every step.
-/

namespace IntervalSums.CutJoint
open CutPaths CutGraph CutLocal CutCompose CutVector Mixed
noncomputable section

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {V G S J Z A Y C I D : Type} {n h l B : ℕ}
    {M : CutFormulation.Instance Y C I D A n h l} (P : Base M V G)
    (W : Instance (n+1) G S J Z) [Fintype C] [Fintype I] [Fintype D] [Fintype Z]

theorem payoff (T : Tables C I) (label : D → G → A) (ha : ReadsArc M P.arc label)
    (f : Fin (n+1) → G → ℝ) (cost : Y → ℝ) (hc : ∀ y, ∑ j, f j (P.arc y j) = cost y)
    (w : D → ℝ) (v : Z → ℝ) (x : Expanded Y C n B) :
    (scalar (P.expand B) Prod.fst W).payoff (Base.reward M T label w f) v
        (transition M P.arc x) =
      value w (value v (cost x.1) (W.value (P.arc x.1))) (M.output T x) -
        charge (alpha M.query w) (M.bad T) x := by
  rw [Instance.payoff,objective,← P.reward_sum T label ha w cost f hc x]
  change M.penalized T cost w x + ∑ d, v d * W.value (P.arc x.1) d = _
  unfold CutFormulation.Instance.penalized value
  ring

variable [Fintype G] [Fintype V] [DecidableEq C] [Fintype J]
    [Nonempty J] [Nonempty C] [Nonempty I] {ε η : ℝ}

/-- The signed algorithm. The scalar DP uses the expanded alphabet size
and state count. Only the vector coefficients enter the choice of tables. -/
theorem signed (label : D → G → A) (ha : ReadsArc M P.arc label)
    (w : D → ℝ) (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4)
    (hη : 0 < η) (h1 : η ≤ 1) :
    let B := bits (Fintype.card I) (Fintype.card C) h l (ε / 4)
    let L := scalar (P.expand B) Prod.fst W
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∃ U : Scale.Reduction (n+1) (Scale.scales L) (η/2), Scale.Certified L U ∧
      ∀ (v : Z → ℝ) (f : Fin (n+1) → G → ℝ) (cost : Y → ℝ),
        (∀ y, ∑ j, f j (P.arc y j) = cost y) →
        let out := Compact.run L U v (Base.reward M T label w f)
        out.visits ≤ Compact.bound (n+1) U.H (Fintype.card (V × State C (M.g n) B))
          (Fintype.card (Edge G C (M.g n) B)) η ∧
        (out.answer = none ↔ ¬ Nonempty Y) ∧
        ∀ z r, out.answer = some (z,r) → z.nodes ≤ (n+2)*(U.H+2) ∧
          ∃ x : Expanded Y C n B,
            (∀ g, (Decorated.forget z).total (Ordinary.emit g) =
              ∑ j, g j (transition M P.arc x j)) ∧
            ∀ y, value w (value v (cost y) (W.value (P.arc y))) (M.actual y) -
              (η * mass v + ε * mass w) ≤
              value w (value v (cost x.1) (W.value (P.arc x.1))) (M.actual x.1) := by
  intro B L
  obtain ⟨T,ht,hw⟩ := M.extend (alpha M.query w) (alpha_nonneg M.query w)
    (by positivity : 0 < ε / 4)
  simp_rw [sum_alpha] at hw
  obtain ⟨U,hu,h⟩ := Compact.compact_dp L (Nat.succ_pos n) hη h1
  refine ⟨T,ht,U,hu,?_⟩
  intro v f cost hc out
  obtain ⟨hv,hn,hs⟩ := h v (Base.reward M T label w f)
  refine ⟨hv,hn.trans (not_congr ?_),?_⟩
  · constructor
    · rintro ⟨p,hp⟩
      obtain ⟨x,_⟩ := (P.legal_iff B p).mp ((accepted _ _ _ p).mp hp)
      exact ⟨x.1⟩
    · rintro ⟨y⟩
      let x : Expanded Y C n B := (y,fun _ _ => ⟨0,by positivity⟩)
      exact ⟨_,(accepted _ _ _ _).mpr (P.legal_transition x)⟩
  intro z r hz
  obtain ⟨hnodes,p,hp,hg,hbest⟩ := hs z r hz
  obtain ⟨x,rfl⟩ := (P.legal_iff B p).mp ((accepted _ _ _ _).mp hp)
  refine ⟨hnodes,x,hg,CutCompose.signed_path cost (fun y => W.value (P.arc y))
    M.actual Prod.fst w v (M.error T) (by positivity) hl hw x ?_⟩
  intro u
  have ht := hbest (transition M P.arc u) ((accepted _ _ _ _).mpr (P.legal_transition u))
  rw [payoff P W T label ha f cost hc w v u,payoff P W T label ha f cost hc w v x] at ht
  exact ht

end
end IntervalSums.CutJoint
