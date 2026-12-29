/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The gate at a descending verification position

The source is the ancestor of the tuple's lower cut. The first three
colors request the source itself, its left neighbor and its right
neighbor, respectively. All remaining colors are vacant.
-/
namespace IntervalSums.Signed.Gram.PairRead
open Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (C : Cuts) (u : ℕ) (b : Fin 16)
    (d : Fin (Full.cap m)) (t : Fin (m+1))
    (missing : Bool) (p : ShortHeader.Tag m → ℕ → ℕ → Bool) (q : ℕ → ℕ → Bool)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def downSide (b : Fin 16) : Option Bool :=
  if b.val = 0 then none else some (decide (b.val = 2))

def downTag : ShortHeader.Tag m :=
  (d,heightTag t,⟨b.val % 4,Nat.mod_lt _ (by decide)⟩)

def downTest : Test Tuple :=
  if b.val < 3 ∧ t.val ≤ m - d.val/2 then
    testAt (cut C n) (u+t.val) (downSide b) missing (p (downTag b d t)) q
  else Test.fixed (if missing then 1 else 0)

variable (r : Cuts.Realized n H m u C)
local notation "col" => firstThree Cuts.colors

theorem color_near (v : r.X.Down m u r.x) :
    Cuts.Nearby (downSide (col v.color)) (r.x / 2^v.depth) v.target := by
  rw [← v.ancestor]
  have hi := v.near
  change Cuts.Nearby (if v.color.val = 0 then none else some (decide (v.color.val = 2))) _ _
  unfold Visit.color
  split_ifs <;> simp [Cuts.Nearby] <;> omega

theorem down_assigned (v : r.X.Down m u r.x) :
    (Cuts.allBlocks r.cuts r.occ (col v.color) ⟨v.k,.inr (.inl v.level)⟩).map
      (fun a => p a.tag a.source.lo (a.source.hi+1) && q a.target.lo (a.target.hi+1)) =
      some (passes (p (downTag (col v.color) v.k v.level)) v.src && passes q v.dst) := by
  have he := Cuts.path_assigned r.cuts r.occ (.inr v)
  change Cuts.allBlocks r.cuts r.occ (col v.color) ⟨v.k,.inr (.inl v.level)⟩ =
    some (r.cuts.left.symm ▸ v.touching : Touching n v.k C.lo) at he
  rw [he,Option.map_some]
  suffices ∀ (j : ℕ) (h : (r.X.block u r.x).lo = j),
      let a := (h ▸ v.touching : Touching n v.k j)
      (p a.tag a.source.lo (a.source.hi+1) && q a.target.lo (a.target.hi+1)) =
      (passes (p (downTag (col v.color) v.k v.level)) v.src && passes q v.dst)
      from congrArg some (this _ _)
  rintro _ rfl
  have ht : v.touching.tag = downTag (col v.color) v.k v.level := by
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    change v.color.val = v.color.val % 4
    exact (Nat.mod_eq_of_lt (by omega)).symm
  dsimp only
  rw [ht]
  rfl

private theorem color_path (hb : b.val < 3) (hd : t.val ≤ m - d.val/2)
    {j : ℕ} (hj : j ∈ r.X.occupied (u+t.val))
    (hs : Cuts.Nearby (downSide b) (r.x / 2^t.val) j) :
    ∃ z, Cuts.pathIndex Cuts.colors r.X m u r.x z = (b,⟨d,.inr (.inl t)⟩) := by
  have he : j = r.x/2^t.val ∨ j+1 = r.x/2^t.val ∨ r.x/2^t.val+1 = j := by
    unfold downSide at hs
    split_ifs at hs <;> simp [Cuts.Nearby] at hs <;> (try split_ifs at hs) <;> tauto
  let v : r.X.Down m u r.x := ⟨d,t.val,r.x/2^t.val,j,r.occ,hd,rfl,hj,he⟩
  refine ⟨.inr v,Prod.ext (Fin.ext ?_) rfl⟩
  change v.color.val = b.val
  unfold Visit.color
  dsimp only [v]
  unfold downSide at hs
  split_ifs at hs <;> simp [Cuts.Nearby] at hs <;> split_ifs at * <;> simp <;> omega

theorem down_value {y : Flow.Tree Tuple}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = r.X.r i) :
    (downTest C u b d t missing p q).eval y =
      if ((Cuts.allBlocks r.cuts r.occ b ⟨d,.inr (.inl t)⟩).map fun a =>
        p a.tag a.source.lo (a.source.hi+1) && q a.target.lo (a.target.hi+1)).getD missing
      then 1 else 0 := by
  by_cases hm : ∃ z, Cuts.pathIndex Cuts.colors r.X m u r.x z = (b,⟨d,.inr (.inl t)⟩)
  · obtain ⟨a|v,ha⟩ := hm
    · have h : none = some t :=
        congrArg Route.level (Route.injective (show Route.source a.route = Route.source (⟨d,.inr t⟩ : Route m) from congrArg Prod.snd ha))
      contradiction
    have hb : col v.color = b := congrArg Prod.fst ha
    have hd : v.k = d := congrArg (fun z => z.2.1) ha
    have ht : some v.level = some t :=
      congrArg Route.level (Route.injective (show Route.source v.route = Route.source (⟨d,.inr t⟩ : Route m) from congrArg Prod.snd ha))
    rw [← hb,← hd,← Option.some.inj ht,down_assigned C u p q r v]
    have hc : (col v.color).val < 3 := v.color.isLt
    rw [downTest,if_pos ⟨hc,v.fit⟩,testAt_value _ _ _ _ _ _ hx hr,index_eq C u r,result]
    refine congrArg (fun b : Bool => if b then (1:ℚ) else 0) ?_
    simp only [Visit.level]
    rw [(selected_eq _ _ _ _ _).mpr ⟨v.occupied,color_near C u r v⟩]
    rw [← v.ancestor]
    rfl
  have he : Cuts.allBlocks r.cuts r.occ b ⟨d,.inr (.inl t)⟩ = none :=
    put_other (D := fun w : Fin 16 × Source m =>
      Option (Touching n w.2.1 (C.ref Cuts.colors w.1 w.2)))
      (Cuts.pathIndex Cuts.colors r.X m u r.x) (fun z => some (Cuts.pathBlock Cuts.colors r.cuts z))
      (fun w => Cuts.grids r.cuts r.occ w.1 w.2) (b,⟨d,.inr (.inl t)⟩)
      (fun z hz => hm ⟨z,hz⟩)
  rw [he,Option.map_none,Option.getD_none,downTest]
  split
  · next hb =>
    rw [testAt_value _ _ _ _ _ _ hx hr,index_eq C u r,result]
    rw [(selected_none _ _ _ _).mpr (by
      rintro ⟨j,hj,hj'⟩
      exact hm (color_path C u b d t r hb.1 hb.2 hj hj'))]
    rfl
  rw [Test.eval_fixed]

end IntervalSums.Signed.Gram.PairRead
