/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleEdges
public import IntervalSums.StateOnce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Support of a local realization and its image under a tuple map

A positive choice of seed and a positive local draw at an occupied tuple
give positive mass in the full catalogue. The converse is used to
extract an origin from an observed tuple.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Finset Flow Flow.System Upper.NamedKey

noncomputable section

private theorem avg_pos_of_draw {A : Type} (L : Law A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) (i : L.Ω) (hi : 0 < L.weight i) (h : 0 < f (L.draw i)) :
    0 < L.avg f :=
  (mul_pos hi h).trans_le (single_le_sum (f := fun j => L.weight j * f (L.draw j))
    (fun j _ => mul_nonneg (L.nonneg j) (hf _)) (mem_univ i))

theorem local_mass_of_draw {n m M r e : ℕ} {Ω J S T U V B : Type} [Fintype V]
    [DecidableEq V] [DecidableEq T] {A : Layout n m M r e Ω J}
    {H : System S T} {G : System U V} {p : Projection H G} {x : Ω → Flow.Tree V}
    {D : V → A.Choices T} (a : Layout.Assignment p x D B)
    (ω : Ω) (t : T) (hv : 0 < (x ω).count (p.tuple t))
    (i : a.seed.Ω) (hi : 0 < a.seed.weight i)
    (j : (a.localDraw ω _ hv (a.seed.draw i)).all.law.Ω)
    (hj : 0 < (a.localDraw ω _ hv (a.seed.draw i)).all.law.weight j)
    (he : (a.localDraw ω _ hv (a.seed.draw i)).all.law.draw j = t) :
    0 < Layout.Choices.mass D ω t := by
  rw [Layout.Choices.test_mass]
  refine sum_pos' ?_ ⟨p.tuple t,mem_univ _,?_⟩
  · intro v _
    rcases ((x ω).count_nonneg v).eq_or_lt with hz|hp
    · rw [a.absent _ _ hz.symm]
    rw [a.occupied _ _ hp]
    exact mul_nonneg hp.le (a.seed.avg_nonneg (fun _ _ =>
      Law.avg_nonneg _ (fun _ _ => ite_nonneg zero_le_one le_rfl)))
  rw [a.occupied _ _ hv]
  refine mul_pos hv (avg_pos_of_draw _ _ (fun _ => Law.avg_nonneg _
    (fun _ _ => ite_nonneg zero_le_one le_rfl)) i hi ?_)
  exact avg_pos_of_draw _ _ (fun _ => ite_nonneg zero_le_one le_rfl) j hj
    (by rw [if_pos he]; exact zero_lt_one)

theorem preimage_of_count {T Y : Type} [DecidableEq T] [DecidableEq Y]
    (p : T → Y) (x : Flow.Tree T) (y : Y) (hy : 0 < (x.map p).count y) :
    ∃ t, 0 < x.count t ∧ p t = y := by
  induction x with
  | leaf a =>
    exact ⟨a,Flow.Tree.count_leaf_pos.mpr rfl,Flow.Tree.count_leaf_pos.mp hy⟩
  | unary a x ih =>
    rcases Flow.Tree.count_unary_pos.mp hy with h|h
    · exact ⟨a,Flow.Tree.count_unary_pos.mpr (.inl rfl),h⟩
    obtain ⟨t,ht,he⟩ := ih h
    exact ⟨t,Flow.Tree.count_unary_pos.mpr (.inr ht),he⟩
  | split a x z ih iz =>
    rcases Flow.Tree.count_split_pos.mp hy with h|h|h
    · exact ⟨a,Flow.Tree.count_split_pos.mpr (.inl rfl),h⟩
    · obtain ⟨t,ht,he⟩ := ih h
      exact ⟨t,Flow.Tree.count_split_pos.mpr (.inr (.inl ht)),he⟩
    obtain ⟨t,ht,he⟩ := iz h
    exact ⟨t,Flow.Tree.count_split_pos.mpr (.inr (.inr ht)),he⟩

theorem map_comp {T Y X : Type} (p : T → Y) (q : Y → X) (x : Flow.Tree T) :
    (x.map p).map q = x.map (q ∘ p) := by
  induction x <;> simp_all [Flow.Tree.map]

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
