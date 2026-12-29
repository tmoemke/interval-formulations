/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rounding with a layout chosen after the signed word coefficients

The LP uses a fixed matrix of nonnegative observations and fixed output
scores. For a particular affine representation and a particular
objective, the proof can choose a local layout and a rounding plan. Both
numerical bounds are tested only at that affine representation.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Flow Flow.System Signed Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Plan.states Plan.tuples Plan.eqS Plan.eqT

variable {n : ℕ} {S A I D C : Type} [Fintype A] [Fintype D]
    (X : Instance n A S I D)

namespace Plan
variable {m P r e H : ℕ} {J : Type}
    (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (Y : AcceptedWord X → D → ℝ)
    (L : Plan X B)

theorem round_at (s : AcceptedWord X → ℝ) (ht : ∑ ω, s ω = 1)
    (hp : Positive s (records X B a h)) (w : D → ℝ) (u v : ℝ)
    (first : 0 ≤ eval s (fun ω =>
      (L.jointLaw X B ω).avg (Flow.Tree.total L.score) + u - ∑ d, w d * Y ω d))
    (second : let K := (sampler X _ (L.sample X B a h) L.separated s ht hp).law
              K.avg (Flow.Tree.total L.score) ≤
                K.avg (fun x => ∑ d, w d * X.value (L.decode x) d) + v) :
    ∃ z : D → ℝ, (table s (fun ω => letters ω.val),z) ∈ jointHull X ∧
      ∑ d, w d * table s Y d ≤ (∑ d, w d * z d) + (u+v) := by

  let k := sampler X _ (L.sample X B a h) L.separated s ht hp
  let K := k.law
  have eq (f : L.T → ℝ) :
      K.avg (Flow.Tree.total f) = eval s (fun ω => (L.jointLaw X B ω).avg (Flow.Tree.total f)) :=
    (k.avg_total f).trans (signed_total s _ f)
  have hn : (K.map L.decode).Normal := by
    simpa [Law.Normal] using k.normal
  have hx := hull_of_law X (K.map L.decode) hn (fun i hi => L.accepted _ (k.supports i hi))
  have hy : (fun i => (K.map L.decode).avg fun x => letters x i) =
      table s (fun ω => letters ω.val) := by
    funext i
    change K.avg (fun x => letters (L.decode x) i) = _
    rw [K.avg_congr (g := Flow.Tree.total (L.emit i))
      (fun j hj => (L.letter _ (k.supports j hj) i).symm),eq]
    simp only [L.emission,table]
  rw [hy] at hx
  refine ⟨_,hx,?_⟩
  simp only [eval,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,ht,one_mul] at first
  rw [sub_nonneg] at first
  have h₂ : eval s (fun ω => (L.jointLaw X B ω).avg (Flow.Tree.total L.score)) ≤
      (∑ d, w d * (K.map L.decode).avg (fun x => X.value x d)) + v := by
    rw [← eq]
    refine second.trans_eq ?_
    congr 1
    simp only [Law.avg,Law.map,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

  have h₃ : ∑ d, w d * table s Y d = eval s (fun ω => ∑ d, w d * Y ω d) := by
    simp only [table,eval,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun d _ => mul_left_comm _ _ _
  rw [h₃]
  exact first.trans ((add_le_add_left h₂ u).trans_eq (by ring))

end Plan

variable (m P r e H : ℕ) (J : Type)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (N : AcceptedWord X → C → ℝ)
    (Y : AcceptedWord X → D → ℝ)
    [Fintype I] [Nonempty I] (p : Exponent) {μ : I → ℝ} {ε budget : ℝ}

def Adaptive (μ : I → ℝ) (ε : ℝ) : Prop :=
  ∀ (s : AcceptedWord X → ℝ) (ht : ∑ ω, s ω = 1), Positive s N → ∀ w : D → ℝ,
    ∃ (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J) (L : Plan X B)
      (hp : Positive s (records X B a h)) (u v : ℝ),
      (0 ≤ eval s (fun ω =>
         (L.jointLaw X B ω).avg (Flow.Tree.total L.score) + u - ∑ d, w d * Y ω d)) ∧
      (let K := (sampler X _ (L.sample X B a h) L.separated s ht hp).law
       K.avg (Flow.Tree.total L.score) ≤
         K.avg (fun x => ∑ d, w d * X.value (L.decode x) d) + v) ∧
      u + v ≤ ε * dual (fun d => (X.addr d).index) μ p w


theorem adaptive_rounds (hl : Adaptive X m P r e H J a h N Y p μ ε) :
    Rounds X N Y p μ ε := by
  intro s ht hp w
  obtain ⟨B,L,hp',u,v,h₁,h₂,hb⟩ := hl s ht hp w
  obtain ⟨z,hz,hz'⟩ := L.round_at X B a h Y s ht hp' w u v h₁ h₂
  exact ⟨z,hz,hz'.trans (add_le_add_right hb _)⟩

variable [Finite C]

theorem jointLP_of_rounds (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hn : ∀ ω c, 0 ≤ N ω c) (hr : Rounds X N Y p μ ε) (hb : (Nat.card C : ℝ) ≤ budget) :
    JointLP X μ p ε budget := by
  letI := Fintype.ofFinite C
  obtain ⟨row,hrow⟩ := Signed.lp X N Y
  rw [Nat.card_eq_fintype_card] at hb
  exact ⟨C,inferInstance,hb,row,_,of_rounds X N Y p hμ hs he hn hr,hrow⟩

theorem adaptiveLP (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hn : ∀ ω c, 0 ≤ N ω c) (hl : Adaptive X m P r e H J a h N Y p μ ε)
    (hb : (Nat.card C : ℝ) ≤ budget) :
    JointLP X μ p ε budget :=
  jointLP_of_rounds X N Y p hμ hs he hn (adaptive_rounds X m P r e H J a h N Y p hl) hb

end
end IntervalSums.Upper.NamedKey.Program

