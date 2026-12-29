/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ranks at a fixed truthful input

If all local witnesses use one input, every projected tuple occurs
in the fixed shifted derivation. Its root cannot be a child, and
its source states determine the next tuples uniquely. Hence the
whole projected tree and, in particular, its rank vector are fixed.
-/
namespace IntervalSums.Flow.System
noncomputable section

variable {S V : Type} [DecidableEq V] {G : System S V}
    {s r : S} {x y : Tree V}

private theorem root_of_occurring {v : V} (hx : G.Valid s x) (hG : G.RootsSeparate)
    (hv : 0 < x.count v) (hr : G.root (G.src v)) : G.src v = s := by
  induction hx with
  | leaf t _ => exact congrArg G.src (Tree.count_leaf_pos.mp hv).symm
  | @unary t q h _ _ ih =>
    rcases Tree.count_unary_pos.mp hv with rfl|hp
    · rfl
    · exact (hG t q (ih hp ▸ hr) (by rw [h]; rfl)).elim
  | @split t q p h _ _ _ _ ih ih' =>
    rcases Tree.count_split_pos.mp hv with rfl|hp|hp
    · rfl
    · exact (hG t q (ih hp ▸ hr) (by rw [h]; exact Or.inl rfl)).elim
    · exact (hG t p (ih' hp ▸ hr) (by rw [h]; exact Or.inr rfl)).elim

private theorem fixed_choices (allowed : V → Prop)
    (hu : ∀ a b, allowed a → allowed b → G.src a = G.src b → a = b)
    (hx : G.Valid s x) (hy : G.Valid r y) (hs : s = r)
    (ha : ∀ a, 0 < x.count a → allowed a)
    (hb : ∀ b, 0 < y.count b → allowed b) : x = y := by
  induction hx generalizing r y with
  | leaf t h =>
    have he := hu t y.top (ha _ (Tree.count_top_pos _)) (hb _ (Tree.count_top_pos _))
      (hs.trans hy.top.symm)
    cases hy <;> change t = _ at he <;> simp only [Tree.top] at he <;> subst_vars <;>
      simp_all

  | unary t h hx ih =>
    have he := hu t y.top (ha _ (Tree.count_top_pos _)) (hb _ (Tree.count_top_pos _))
      (hs.trans hy.top.symm)
    cases hy with
    | leaf v h' | split v h' =>
      simp only [Tree.top] at he
      subst t
      simp [h] at h'
    | unary v h' hy =>
      simp only [Tree.top] at he
      subst t
      have hh := Branch.unary.inj (h.symm.trans h')
      exact congrArg (Tree.unary v) (ih hy hh
        (fun a ha' => ha a (Tree.count_unary_pos.mpr (Or.inr ha')))
        (fun a ha' => hb a (Tree.count_unary_pos.mpr (Or.inr ha'))))
  | split t h hx hx' ih ih' =>
    have he := hu t y.top (ha _ (Tree.count_top_pos _)) (hb _ (Tree.count_top_pos _))
      (hs.trans hy.top.symm)
    cases hy with
    | leaf v h' | unary v h' =>
      simp only [Tree.top] at he
      subst t
      simp [h] at h'
    | split v h' hy hy' =>
      simp only [Tree.top] at he
      subst t
      have hh := Branch.split.inj (h.symm.trans h')
      exact congrArg₂ (Tree.split v)
        (ih hy hh.1
          (fun a ha' => ha a (Tree.count_split_pos.mpr (Or.inr (Or.inl ha'))))
          (fun a ha' => hb a (Tree.count_split_pos.mpr (Or.inr (Or.inl ha')))))
        (ih' hy' hh.2
          (fun a ha' => ha a (Tree.count_split_pos.mpr (Or.inr (Or.inr ha'))))
          (fun a ha' => hb a (Tree.count_split_pos.mpr (Or.inr (Or.inr ha')))))
theorem Accepted.eq_of_fixed_choices (hx : G.Accepted x) (hy : G.Accepted y)
    (hG : G.RootsSeparate)
    (hs : ∀ a, 0 < x.count a → 0 < y.count a)
    (hu : ∀ a b, 0 < y.count a → 0 < y.count b → G.src a = G.src b → a = b) :
    x = y := by
  have he := root_of_occurring hy.2 hG (hs _ x.count_top_pos) hx.1
  exact fixed_choices _ hu hx.2 hy.2 he hs (fun _ h => h)

end
end IntervalSums.Flow.System

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}


variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

include H

local notation "truth" => pick P V k hε hε'
local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe

theorem truthful_tree (ω : Samples P V) (hw : ∀ t, 0 < T.count t → witness ω t) :
    T.map Prod.fst = truth ω := by
  refine H.projected.eq_of_fixed_choices
    (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec.1
    ((eraseProjection (rules k)).rootsSeparate (ordinary_rootsSeparate P _ _ _ _)) ?_
    (fun _ _ => TurnRead.source_unique P V k hε hε' ω)
  intro v hv
  by_contra hp
  apply hv.ne'
  unfold Flow.Tree.count
  rw [Flow.Tree.map_total,← T.sum_nodes]
  refine Finset.sum_eq_zero fun j _ => if_neg ?_
  intro he
  have hj : 0 < T.count (T.tupleAt j) := by
    rw [← T.count_nodes]
    exact Finset.sum_pos (fun _ _ => one_pos)
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hw' := hw (T.tupleAt j) hj
  exact hp (by rw [← he,hw'.tuple]; exact hw'.occurs)

theorem truthful_ranks (ω : Samples P V) (hw : ∀ t, 0 < T.count t → witness ω t) :
    H.ranks = shifted P V ω := by
  have he : H.ranks.r = (shifted P V ω).r := by
    funext j
    rw [H.ranks_eq,H.truthful_tree ω hw]
    exact (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec.2.2 j
  suffices ∀ X Y : RankData n V.H, X.r = Y.r → X = Y from this _ _ he
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  cases h
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
