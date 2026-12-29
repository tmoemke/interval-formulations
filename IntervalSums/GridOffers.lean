/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing decoded anchor tests on adjacent tuples

Read the endpoint cells of a fixed representative for each side
and source type. The grid for any actual computation has the same
two cells. Both missing and present neighbors agree across an edge.
-/
namespace IntervalSums.RankData.Cuts
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C C' : Cuts} {Ω I : Type} [Fintype I]

def candidate (t : Fin (m+1)) (b : Bool) : Role m :=
  (t,⟨fun _ => some b,fun he => by cases congrFun he false⟩,0)

def offers (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (u : ℕ) (k : Distance m) : Offers m :=
  fun t a b => cells p w (if b then k (u+t.val) a else PatternRoles.singleton m)
    (candidate t b) a

def searchAt (d : Heights n I H) (u : ℕ) (F : Offers m) (α : I → ℝ) (j : Role m) (a : Bool) :=
  let b := j.2.1.val a == some true
  d.policy (height u j) α (if b then some a else none) (F j.1 a b)

theorem searchAt_parent (d : Heights n I H) (F F' : Offers m) (j : Linked m)
    (hs : F' (parent j).1 = F j.val.1) (α : I → ℝ) (a : Bool) :
    searchAt d (u+1) F' α (parent j) a = searchAt d u F α j.val a := by
  simp only [searchAt,height_parent,hs]
  rfl

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m (u+1) C'))
    (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m (u+1) C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (k k' : Distance m)

include hr hr' hw hw' in
theorem offers_parent (hX : r'.X = r.X) (hx : r'.x = r.x/2) (hk : Agrees k k' u)
    (z : Linked m) :
    offers (placement node' d hn) w' (u+1) k' (parent z).1 =
      offers (placement node d hn) w u k z.val.1 := by
  funext a b
  have hd := hk (u+z.val.1.val) (Nat.lt_add_of_pos_right z.property)
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.val.1.isLt) _)
  rw [offers,offers,cells_eq node' d hn r' hr' w' hw',cells_eq node d hn r hr w hw]
  simp only [candidate,level_parent,target_parent r r' hx z,hX,hd]

include hr hw in
theorem offer_grid (j : Role m) (a b : Bool) (ha : j.2.1.val a = some b) :
    offers (placement node d hn) w u k j.1 a b =
      cells (placement node d hn) w (distance k u j a) j a := by
  rw [offers,cells_eq node d hn r hr w hw,cells_eq node d hn r hr w hw]
  simp only [candidate,indicates,distance,ha,Option.some.injEq,PatternRoles.height]

theorem certified_inside (X : RankData n H) (h i j t : ℕ) (k : Fin (Full.cap m))
    (hc : certifies (d.T h) (some (absoluteCells X h i j (d.T h) k P)) t) :
    (X.block h i).lo ≤ t ∧ t ≤ (X.block h i).hi := by
  obtain ⟨_,he,hc⟩ := hc
  cases he
  let B := X.block h i
  let D := X.block h j
  let g := max (d.T h (B.hi+1) - d.T h B.lo) (d.T h (D.hi+1) - d.T h D.lo)
  have hl : 0 ≤ d.T h B.lo := (d.start h).ge.trans ((d.separated h).strict.monotone (Nat.zero_le _))
  have hr := (d.separated h).strict.monotone (Nat.le_succ_of_le B.nonempty)
  have hp := ShortHeader.placed P (k,0,0) (span := g) hl hr
  exact Anchor.certified_sound (d.separated h) hp.1 hp.2 hc

include hr hw in
theorem chosen_source (j : Role m) (a b : Bool) (t : ℕ) (ha : j.2.1.val a = some b)
    (he : decideSide d u k (offers (placement node d hn) w u k) (height u j) a t = some b) :
    ∃ i, i ∈ r.X.occupied (u+j.1.val) ∧ indicates j.2.1 a i (r.x/2^j.1.val) := by
  have hc := (chosen d u k _ he).1
  rw [offset_height,offer_grid node d hn r hr w hw k j a b ha,
    cells_eq node d hn r hr w hw] at hc
  split at hc
  · rename_i h
    exact ⟨_,h.choose_spec.1,h.choose_spec.2⟩
  obtain ⟨_,h,_⟩ := hc
  contradiction

end
end IntervalSums.RankData.Cuts
