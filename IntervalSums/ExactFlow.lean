/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CompactLP
public import IntervalSums.ExactGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An exact-position flow for common approximation

Use the physical coordinate and impose one row per address. The tag is
still shared by all outputs. This section isolates the condition that
testing rounded marks has the same effect as testing physical marks.
-/
namespace IntervalSums.ExactFlow
open Compact Coordinates Optimization Classical
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

variable {n : ℕ} {A S I D : Type} [Fintype I] [Fintype D]
    (P : Instance n A S I D) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))

def unitWeight (d : D) : D → ℝ := fun i => if i = d then 1 else 0

def output : (Fin n × A) ⊕ D ⊕ D → Tuple P U 0 → ℝ
  | .inl j => Compact.outputs P U 0 (.inl j)
  | .inr (.inl d) => Compact.outputs P U 0 (.inr (.inl d))
  | .inr (.inr d) => Decorated.observe (cost P (Scale.levels P U) (unitWeight d) (exponent ε))

abbrev targets := Flow.coeff (Columns.system P U (exponent ε)) (Columns.marginal P U)
  (Columns.score P U (exponent ε))

def Exact := ∀ z, Columns.rounded P U (exponent ε) 0 z = Columns.score P U (exponent ε) z

theorem agrees (h : Exact P U) {z : Flow.Tree (Tuple P U 0)} (hz : (grammar P U 0).Accepted z)
    {x : Word n A} (hx : P.Accepted x)
    (hp : Scale.permitted P U x (Ordinary.erase (Decorated.forget z)))
    (hf : ∀ f, (Decorated.forget z).total (Ordinary.emit f) = ∑ i, f i (x i)) :
    Flow.agrees (output P U) (targets P U) z
      ⟨(x,Scale.decoded hp),hx,_,hp,rfl⟩ := by
  let L := Scale.levels P U
  let m := exponent ε
  let c : Columns.Column P U := ⟨(x,Scale.decoded hp),hx,_,hp,rfl⟩
  have hw := Compact.agrees P U 0 hz hx hp hf
  rintro (j | d | d)
  · exact hw (.inl j)
  · exact (hw (.inr (.inl d))).trans (congrFun (h c) d)
  · have hh := Protocol.observe (ref := refCost P L (unitWeight d) m)
      (fun _ _ _ ha => cost_eq P L (unitWeight d) ha)
      (Decorated.observe_accepts (cost P L (unitWeight d) m) hz)
    refine hh.trans ((fold_cost P L (unitWeight d) m hp).trans ?_)
    simp only [RankData.penalty,budget,unitWeight,apply_ite abs,abs_one,abs_zero,ite_mul,
      one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl

theorem encodes (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (h : Exact P U) :
    Flow.Encodes (grammar P U 0) (output P U) (targets P U) := by
  constructor
  · intro z hz
    obtain ⟨x,hx,hp,hf⟩ := Ordinary.sound (Decorated.forget_accepted hz)
    exact ⟨_,agrees P U h hz hx hp hf⟩
  · rintro ⟨⟨x,X⟩,hx,T,hp,heq⟩
    change P.Accepted x at hx
    change Scale.permitted P U x T at hp
    change X = Scale.decoded hp at heq
    subst X
    obtain ⟨y,hy,hy',hf⟩ := Ordinary.complete (X := Ordinary.integerTable P U)
      (Scale.digits_pos (by positivity : 0 < ε/2) (by linarith)) hx hp
    subst T
    have ha := Protocol.complete P (Scale.levels P U) 0 (exponent ε) hn hp
    obtain ⟨z,hz,hz',_⟩ := Decorated.complete hy ha
    subst y
    exact ⟨z,hz,agrees P U h hz hx hp hf⟩

variable [Fintype A] [Fintype S]

def projected := Flow.projected (grammar P U 0) (output P U) (fun _ => 324 / 2^exponent ε)

theorem projection (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (h : Exact P U) :
    projected P U = Columns.polytope P U (exponent ε) := by
  letI : Fintype (RankData n U.H) := Optimization.rankFintype n U.H
  exact (encodes P U hn he he' h).projection (grammar P U 0) (Columns.system P U (exponent ε))
    (Columns.marginal P U) (Columns.score P U (exponent ε)) (output P U)

omit [Fintype A] [Fintype S] in
theorem exact_of_le (h : n+1 ≤ 2^exponent ε) : Exact P U :=
  fun z => funext (Geometry.exact_grid_of_le P (Scale.levels P U) z.val.2 _ h)

/-- The physical grid is fine enough for all positions. This single LP
works for every probability vector and all real exponents at once. -/
theorem short [Nonempty I] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hs : n+1 ≤ 2^exponent ε) :
    ∃ U : Scale.Reduction n (Scale.scales P) (ε/2), Scale.Certified P U ∧
      ∀ μ : I → ℝ, (∀ i, 0 < μ i) → ∑ i, μ i = 1 → ∀ p : Mixed.Exponent,
        Mixed.Approx (fun d => (P.addr d).index) μ p ε (jointHull P) (projected P U) := by
  obtain ⟨V,hv,hp⟩ := Columns.simultaneous P hn he he'
  refine ⟨V,hv,?_⟩
  rw [projection P V hn he he' (exact_of_le P V hs)]
  exact hp

theorem short_limit (he : 0 < ε) (he' : ε ≤ 1) (hn : (n : ℝ) ≤ 1/ε) :
    n+1 ≤ 2^exponent ε := by
  have h : (n:ℝ) + 1 ≤ 2^exponent ε := by
    apply le_of_mul_le_mul_right _ he
    rw [add_mul]
    linarith [(le_div_iff₀ he).mp hn,resolution_bound he]
  exact_mod_cast h

end
end IntervalSums.ExactFlow
