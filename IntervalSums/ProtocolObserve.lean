/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Protocol

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading any verified observable on a protocol tree

The packet checks and turn updates are independent of the local charge.
One can therefore evaluate a different price on the same labels whenever
its value on a verified tag agrees with the specified subtree cost.
-/
namespace IntervalSums.Protocol
open Marks
noncomputable section

variable {n H m : ℕ} {A S I D : Type} {P : Instance n A S I D}
    {L : Levels I H} [Fintype D] {w : D → ℝ}
    {price : ℕ → ℕ → ℕ → Tag n m → ℝ} {ref : Tree.BlockCost}
    {T : Tree} {v : ℝ}

theorem observe_aux {e l u : ℕ} {x : Option (Tag n m)}
    (hprice : ∀ {Y : Tree} {h a i j : ℕ} {b : Tag n m}, i < j →
      correct P L w b Y h i j → opens P L w b h i j → b.2.2 = Turns.memory _ a →
      price h i j b = ref Y h a i j)
    (ht : ({ rules P L w m with price := price } : Decorated.Rules (Tag n m)).Annotated
      T e l u x v) :
    Good P L w T e l u x ∧ ∀ a, Here a x → v = T.foldWith ref e a l u := by
  induction ht with
  | gap => exact ⟨rfl,fun _ _ => rfl⟩
  | @leaf l u b hlt ok =>
    change opens P L w b 0 l u ∧ correct P L w b .leaf 0 l u at ok
    refine ⟨ok.2,fun a ha => ?_⟩
    rw [Tree.foldWith,if_pos hlt]
    exact hprice hlt ok.2 ok.1 ha
  | @node Y Z e l s u b x y v z hlt ok _ _ ihL ihR =>
    change step P L w e l s u b x y at ok
    have hc := parent_ok ok ihL.1 ihR.1
    refine ⟨hc,fun a ha => ?_⟩
    rw [Here] at ha
    change price (e+1) l u b + (v+z) = _
    rw [Tree.foldWith,if_pos hlt,hprice hlt hc ok.1 ha,
      ihL.2 _ (child_turn ha ok.2.1),ihR.2 _ (child_turn ha ok.2.2.1)]
    rfl

/-- An accepted evaluation is exactly the recursive sum of the reference
cost, with the absolute dyadic index reconstructed from the root. -/
theorem observe
    (hprice : ∀ {Y : Tree} {h a i j : ℕ} {b : Tag n m}, i < j →
      correct P L w b Y h i j → opens P L w b h i j → b.2.2 = Turns.memory _ a →
      price h i j b = ref Y h a i j)
    (ht : ({ rules P L w m with price := price } : Decorated.Rules (Tag n m)).Accepts
      T n H v) :
    v = T.foldWith ref (H+1) 0 0 (n+1) := by
  obtain ⟨b,hb,h⟩ := ht
  exact (observe_aux hprice h).2 0 hb

end
end IntervalSums.Protocol
