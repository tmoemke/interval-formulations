/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodePlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Addressing each installed source

A rising arm uses the last cut before, or the first cut after, its
shared boundary. Descending checks and target grids use the ordinary
lower cut. Grid neighbors are selected by direction, without knowing
their absolute rank or the size of the intervening rank tree.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x : ℕ} {R : RankData n H} (C : Cuts)

def readingRight (b : Fin 16) := ∃ y, colors (Arm.colors (y,true)) = b

local instance (b : Fin 16) : Decidable (readingRight b) :=
  inferInstanceAs (Decidable (∃ y, colors (Arm.colors (y,true)) = b))

theorem readingRight_iff (r s : Bool) : readingRight (colors (Arm.colors (r,s))) ↔ s = true := by
  constructor
  · rintro ⟨y,hy⟩
    exact (congrArg Prod.snd (Arm.colors.injective (colors.injective hy))).symm
  · rintro rfl
    exact ⟨r,rfl⟩

def physicalCut (b : Fin 16) (i : Source m) :=
  match i.2 with
  | .inl _ => if readingRight b then C.ref colors b i else C.ref colors b i - 1
  | .inr _ => C.lo

def addressCut (n : ℕ) (b : Fin 16) (i : Source m) : Fin (n+1) :=
  ⟨min (C.physicalCut b i) n,Nat.lt_succ_of_le (min_le_right ..)⟩

def gridSide (p : Pattern × Bool) :=
  if p.1.val p.2 = some true then some p.2 else none

def addressSide (b : Fin 16) (i : Source m) :=
  match i.2 with
  | .inr (.inr _) => gridSide (paddedColors.symm b)
  | _ => none

def Nearby (side : Option Bool) (a i : ℕ) : Prop :=
  match side with
  | none => i = a
  | some b => if b then a+1 = i else i+1 = a

def Located (R : RankData n H) (u : ℕ) (b : Fin 16) (i : Source m) (B : Marks.Block) :=
  let h := levelAt u i
  ∃ k, k ∈ R.occupied h ∧ Nearby (addressSide b i) (R.index h (C.addressCut n b i)) k ∧
    B = R.block h k

variable {C}

theorem located_inside {b : Fin 16} {i : Source m} {k h : ℕ}
    (he : levelAt u i = h) (hk : k ∈ R.occupied h) (hs : addressSide b i = none)
    (hl : (R.block h k).lo ≤ C.physicalCut b i)
    (hr : C.physicalCut b i ≤ (R.block h k).hi) :
    C.Located R u b i (R.block h k) := by
  subst h
  refine ⟨k,hk,?_,rfl⟩
  rw [hs]
  exact ((R.mem_block hk _).mp (by
    simp only [addressCut,min_eq_left (hr.trans (R.block_hi _ _))]
    exact ⟨hl,hr⟩)).symm

variable (ok : C.Correct R m u x) (occ : x ∈ R.occupied u)

theorem path_located (z : R.Paths m u x) :
    let j := pathIndex colors R m u x z
    C.Located R u j.1 j.2 (pathBlock colors ok z).source := by
  cases z with
  | inl a =>
    have he : C.physicalCut (colors a.slot.1) (Route.source a.route) =
        if a.sourceRight then (R.block a.h (a.i+1)).lo else (R.block a.h a.i).hi := by
      change (if readingRight (colors (Arm.colors (a.right,a.sourceRight)))
        then C.ref colors (colors a.slot.1) (Route.source a.route)
        else C.ref colors (colors a.slot.1) (Route.source a.route)-1) = _
      simp only [readingRight_iff]
      rw [arm_ref colors ok a,Nat.add_sub_cancel,R.touch a.left_mem a.right_mem]
    have hb : (pathBlock colors ok (.inl a)).source = R.block a.h a.blockIndex := by
      change (if a.sourceRight then R.block a.h (a.i+1) else R.block a.h a.i) = _
      unfold Arm.blockIndex
      split <;> rfl
    dsimp only
    rw [hb]
    apply located_inside (arm_level a) a.block_mem rfl
    · change _ ≤ C.physicalCut (colors a.slot.1) (Route.source a.route)
      rw [he,Arm.blockIndex]
      split
      · exact le_rfl
      exact Marks.Block.nonempty _
    · change C.physicalCut (colors a.slot.1) (Route.source a.route) ≤ _
      rw [he,Arm.blockIndex]
      split
      · exact Marks.Block.nonempty _
      exact le_rfl
  | inr v =>
    have hb : (pathBlock colors ok (.inr v)).source = R.block (u+v.depth) v.source := by
      change (ok.left.symm ▸ v.touching : Touching n v.k C.lo).source = _
      exact (show ∀ (t : ℕ) (h : (R.block u x).lo = t),
        (h ▸ v.touching : Touching n v.k t).source = _ from by rintro _ rfl; rfl) _ _
    dsimp only
    rw [hb]
    apply located_inside (down_level v) v.source_mem rfl
    · exact v.reference.1.trans_eq ok.left.symm
    exact ok.left.le.trans v.reference.2

theorem grid_located (b : Fin 16) (i : Source m) (B : Touching n i.1 (C.ref colors b i))
    (hB : grids ok occ b i = some B) : C.Located R u b i B.source := by
  rcases i with ⟨k,j|j|⟨t,l⟩⟩
  · contradiction
  · contradiction
  change gridChoice ok occ k t (paddedColors.symm b) = some B at hB
  unfold gridChoice at hB
  split at hB
  · rename_i h
    cases Option.some.inj hB
    refine ⟨h.choose,h.choose_spec.1,?_,rfl⟩
    let r : Fin (n+1) := C.addressCut n b (⟨k,.inr (.inr (t,l))⟩ : Source m)
    have hx : R.index u r = x := by
      have hh := (R.block u x).nonempty
      apply (R.mem_block occ _).mp
      change (R.block u x).lo ≤ min C.lo n ∧ min C.lo n ≤ _
      rw [ok.left,min_eq_left (hh.trans (R.block_hi _ _))]
      exact ⟨le_rfl,hh⟩
    change Nearby (gridSide (paddedColors.symm b)) (R.index (u+t.val) r) h.choose
    rw [R.index_add,hx]
    suffices ∀ p : Pattern × Bool, ∀ j, indicates p.1 p.2 j (x/2^t.val) →
        Nearby (gridSide p) (x/2^t.val) j from this _ _ h.choose_spec.2
    intro p j hi
    unfold indicates at hi
    unfold gridSide
    split
    · next hp => rw [if_pos hp] at hi; exact hi
    next hp => rw [if_neg hp] at hi; exact hi
  contradiction

theorem block_located (b : Fin 16) (i : Source m) (B : Touching n i.1 (C.ref colors b i))
    (hB : allBlocks ok occ b i = some B) : C.Located R u b i B.source := by
  by_cases he : ∃ z, pathIndex colors R m u x z = (b,i)
  · obtain ⟨z,hz⟩ := he
    suffices ∀ B : Touching n i.1 (C.ref colors b i),
        allBlocks ok occ b i = some B → C.Located R u b i B.source from this B hB
    change ∀ B : Touching n (b,i).2.1 (C.ref colors (b,i).1 (b,i).2),
      allBlocks ok occ (b,i).1 (b,i).2 = some B → C.Located R u (b,i).1 (b,i).2 B.source
    rw [← hz,path_assigned ok occ]
    rintro _ heq
    cases Option.some.inj heq
    exact path_located ok z
  push Not at he
  apply grid_located ok occ
  exact (put_other (D := fun w : Fin 16 × Source m =>
    Option (Touching n w.2.1 (C.ref colors w.1 w.2))) (pathIndex colors R m u x)
    (fun z => some (pathBlock colors ok z)) (fun w => grids ok occ w.1 w.2)
    (b,i) he).symm.trans hB

end
end IntervalSums.RankData.Cuts
