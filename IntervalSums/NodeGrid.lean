/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodeBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# All target grids at an occupied node

A grid position determines the target depth, pattern and argument.
We assign the corresponding source whenever the indicated neighbor
exists. The unused argument of a one-sided pattern uses the target
as a filler. None of the choices consults an objective.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x : ℕ} {X : RankData n H} {C : Cuts}

def colors : Fin 4 ↪ Fin 16 :=
  ⟨Fin.castLE (by decide), Fin.castLE_injective (by decide)⟩

def indicates (p : Pattern) (a : Bool) (i j : ℕ) :=
  if p.val a = some true then (if a then j+1 = i else i+1 = j) else i = j

theorem unique (p : Pattern) (a : Bool) {i i' j : ℕ}
    (hi : indicates p a i j) (hi' : indicates p a i' j) : i = i' := by
  unfold indicates at *
  split_ifs at * <;> omega

theorem near {p : Pattern} {a : Bool} {i j : ℕ} (hi : indicates p a i j) :
    i = j ∨ i+1 = j ∨ j+1 = i := by
  unfold indicates at hi
  split_ifs at hi <;> tauto

variable (ok : C.Correct X m u x) (occ : x ∈ X.occupied u)

def gridBlock (ok : C.Correct X m u x) (occ : x ∈ X.occupied u)
    (k : Fin (Full.cap m)) (t : Fin (m+1)) (i : ℕ)
    (hi : i ∈ X.occupied (u+t.val)) (hn : i = x/2^t.val ∨ i+1 = x/2^t.val ∨ x/2^t.val+1 = i)
    (a : Bool) : Touching n k C.lo where
  height := ⟨2 * Full.cap m + t.val,by have := t.isLt; unfold Full.cap; omega⟩
  orientation := if a then 1 else 0
  source := X.block (u+t.val) i
  target := X.block (u+t.val) (x/2^t.val)
  source_bound := X.block_hi _ _
  target_bound := X.block_hi _ _
  touch := by
    have hj := X.ancestor_mem occ t.val
    rcases hn with he|he|he
    · rw [he]; exact Or.inr (Or.inr rfl)
    · rw [← he] at hj ⊢
      exact Or.inl (X.touch hi hj)
    · rw [← he] at hi ⊢
      exact Or.inr (Or.inl (X.touch hj hi))
  inside := by
    obtain ⟨hl,hr⟩ := X.block_nested (k := t.val) occ rfl
    rw [ok.left]
    exact Or.inr ⟨hl,(X.block u x).nonempty.trans (hr.trans (Nat.le_succ _))⟩

def gridChoice (ok : C.Correct X m u x) (occ : x ∈ X.occupied u)
    (k : Fin (Full.cap m)) (t : Fin (m+1)) (pair : Pattern × Bool) : Option (Touching n k C.lo) :=
  if h : ∃ i, i ∈ X.occupied (u+t.val) ∧ indicates pair.1 pair.2 i (x/2^t.val)
  then some (gridBlock ok occ k t h.choose h.choose_spec.1 (near h.choose_spec.2) pair.2)
  else none

def grids (ok : C.Correct X m u x) (occ : x ∈ X.occupied u) (b : Fin 16) :
    ∀ j : Source m, Option (Touching n j.1 (C.ref colors b j))
  | ⟨k,.inr (.inr (t,_))⟩ => gridChoice ok occ k t (paddedColors.symm b)
  | ⟨_,.inl _⟩ => none
  | ⟨_,.inr (.inl _)⟩ => none

def allBlocks (ok : C.Correct X m u x) (occ : x ∈ X.occupied u) :=
  blocks colors ok (grids ok occ)

theorem grid_assigned (k : Fin (Full.cap m)) (j : Role m) (a : Bool)
    (i : ℕ) (hi : i ∈ X.occupied (u+j.1.val))
    (h : indicates j.2.1 a i (x/2^j.1.val)) :
    allBlocks ok occ (paddedColors (j.2.1,a)) (grid j k) =
      some (gridBlock ok occ k j.1 i hi (near h) a) := by
  rw [allBlocks,grid_kept]
  change gridChoice ok occ k j.1 (paddedColors.symm (paddedColors (j.2.1,a))) = _
  rw [Equiv.symm_apply_apply,gridChoice]
  split
  · rename_i h'
    have he := unique _ _ h'.choose_spec.2 h
    subst i
    rfl
  · rename_i h'
    exact (h' ⟨i,hi,h⟩).elim

theorem path_assigned (z : X.Paths m u x) :
    let j := pathIndex colors X m u x z
    allBlocks ok occ j.1 j.2 = some (pathBlock colors ok z) :=
  assigned colors ok (grids ok occ) z

end
end IntervalSums.RankData.Cuts
