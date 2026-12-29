/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StateOnce
public import IntervalSums.PairWire

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Propagation through the support of a finite derivation

It suffices to check equality on matching child and source ports
of tuples of positive count. The ordinary rules can have zero, one
or two children.
-/
namespace IntervalSums.Flow.System.Valid
open Upper.NamedKey.GridFit

variable {S T X : Type} {G : System S T} [DecidableEq T] {s : S} {y : Tree T}

theorem propagate (hy : G.Valid s y) (mark : T → X)
    (step : ∀ t u, 0 < y.count t → 0 < y.count u → ∀ b,
      G.port t (Wire.side b) = G.port u .source → mark t = mark u)
    {t : T} (ht : 0 < y.count t) : mark y.top = mark t := by
  induction hy with
  | leaf a _ =>
    obtain rfl := Tree.count_leaf_pos.mp ht
    rfl
  | unary a e h ih =>
    rename_i _ x
    have inc : ∀ u, 0 < x.count u → 0 < (Tree.unary a x).count u :=
      fun _ hu => Tree.count_unary_pos.mpr (.inr hu)
    rcases Tree.count_unary_pos.mp ht with rfl|hp
    · rfl
    refine (step a x.top (Tree.count_top_pos (.unary a x)) (inc _ x.count_top_pos) false ?_).trans
      (ih (fun t u ht hu => step _ _ (inc t ht) (inc u hu)) hp)
    simp [Wire.side,port,e,h.top]
  | split a e h h' ih ih' =>
    rename_i _ _ x z
    have left : ∀ u, 0 < x.count u → 0 < (Tree.split a x z).count u :=
      fun _ hu => Tree.count_split_pos.mpr (.inr (.inl hu))
    have right : ∀ u, 0 < z.count u → 0 < (Tree.split a x z).count u :=
      fun _ hu => Tree.count_split_pos.mpr (.inr (.inr hu))
    rcases Tree.count_split_pos.mp ht with rfl|hp|hp
    · rfl
    · refine (step a x.top (Tree.count_top_pos (.split a x z)) (left _ x.count_top_pos) false ?_).trans
        (ih (fun t u ht hu => step _ _ (left t ht) (left u hu)) hp)
      simp [Wire.side,port,e,h.top]
    · refine (step a z.top (Tree.count_top_pos (.split a x z)) (right _ z.count_top_pos) true ?_).trans
        (ih' (fun t u ht hu => step _ _ (right t ht) (right u hu)) hp)
      simp [Wire.side,port,e,h'.top]

end IntervalSums.Flow.System.Valid
