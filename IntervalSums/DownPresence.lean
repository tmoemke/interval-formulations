/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DownTransferEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending slots on both ends of a labelled edge

Each occupied child of a rank block inherits all descending requests
whose depth still fits after a step. Thus the active slots of positive
depth and their decoded endpoint cells are determined by the parent.
-/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x u' x' P : ℕ} {C C' : Cuts} {Ω I : Type} {X X' : RankData n H}

namespace Upper.NamedKey.DownSlots.Visit

variable (v : X'.Down m u' x') (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (occ : x ∈ X.occupied u) (hv : v.depth < m-v.k.val/2)

/-- Move a descending request into either occupied child. -/
def child : X.Down m u x where
  k := v.k
  depth := v.depth+1
  source := v.source
  target := v.target
  node := occ
  fit := hv
  ancestor := by rw [v.ancestor,Nat.pow_succ',← Nat.div_div_eq_div_mul,← hx]
  occupied := by rw [← hX,show u+(v.depth+1) = u'+v.depth by omega]; exact v.occupied
  near := v.near

theorem same_child : (v.child hX hu hx occ hv).Same v := by
  refine ⟨hX.symm,?_,rfl,rfl,rfl⟩
  change u+(v.depth+1) = u'+v.depth
  omega

end Upper.NamedKey.DownSlots.Visit

namespace RankData.Cuts

/-- Only descending positions below the stopping depth request a successor. -/
def continues (s : Fin 16 × Route m) : Prop :=
  ∃ t, Route.level s.2 = some t ∧ t.val < m-s.2.1.val/2

def inherited (s : Fin 16 × Route m) : Prop := 0 < ((Route.level s.2).getD 0).val

theorem continues_child {s : Fin 16 × Route m} (hs : continues s) :
    inherited (downChildSlot s) ∧
    Placement.fits (downChildSlot s).2.1 (Route.level (downChildSlot s).2) ∧
    downParentSlot (downChildSlot s) = s := by
  rcases s with ⟨b,k,i|i⟩
  · obtain ⟨t,h,_⟩ := hs
    cases h
  obtain ⟨t,h,ht⟩ := hs
  change some i = some t at h
  cases h
  change i.val < m-k.val/2 at ht
  change 0 < min (i.val+1) m ∧ min (i.val+1) m ≤ m-k.val/2 ∧
    (b,(⟨k,.inr ⟨min (i.val+1) m - 1,by omega⟩⟩ : Route m)) = (b,⟨k,.inr i⟩)
  simp only [min_eq_left (show i.val+1 ≤ m by omega),Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _,ht,trivial⟩

theorem inherited_parent {s : Fin 16 × Route m} (hs : inherited s)
    (hf : Placement.fits s.2.1 (Route.level s.2)) :
    continues (downParentSlot s) ∧ downChildSlot (downParentSlot s) = s := by
  rcases s with ⟨b,k,i|i⟩
  · exact (Nat.lt_irrefl 0 hs).elim
  change 0 < i.val at hs
  change i.val ≤ m-k.val/2 at hf
  refine ⟨⟨⟨i.val-1,by omega⟩,rfl,?_⟩,?_⟩
  · change i.val-1 < m-k.val/2
    omega
  change (b,(⟨k,.inr ⟨min (i.val-1+1) m,by omega⟩⟩ : Route m)) = (b,⟨k,.inr i⟩)
  simp only [Nat.sub_add_cancel hs,min_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem child_slot (v : X'.Down m u' x') (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (occ : x ∈ X.occupied u) (hv : v.depth < m-v.k.val/2) :
    downChildSlot (Paths.slot colors (.inr v)) =
      Paths.slot colors (.inr (v.child hX hu hx occ hv)) := by
  change (firstThree colors v.color,(⟨v.k,.inr ⟨min (v.depth+1) m,by omega⟩⟩ : Route m)) =
    (firstThree colors v.color,(⟨v.k,.inr ⟨v.depth+1,by omega⟩⟩ : Route m))
  simp only [min_eq_left (show v.depth+1 ≤ m by omega)]

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)

include hr hr' hw hw'

theorem down_cells {v : r.X.Down m u r.x} {v' : r'.X.Down m u' r'.x} (h : v.Same v') :
    pathCells (placement node d hn) w (Paths.slot colors (.inr v)) =
      pathCells (placement node' d hn) w' (Paths.slot colors (.inr v')) := by
  rw [pathCells_down node d hn r hr w hw v,pathCells_down node' d hn r' hr' w' hw' v']
  simp only [h.height,h.source,h.target,h.distance,h.ranks]

include hX hu hx

theorem down_child_enabled (s : Fin 16 × Route m) (hs : continues s)
    (he : Placement.enabled w'.1 s) :
    Placement.enabled w.1 (downChildSlot s) ∧
      pathCells (placement node d hn) w (downChildSlot s) =
        pathCells (placement node' d hn) w' s := by
  obtain ⟨z,hz⟩ := enabled_path node' d hn r' hr' w' hw' s he
  subst s
  obtain ⟨t,ht,hb⟩ := hs
  cases z with
  | inl a => cases ht
  | inr v =>
    change some v.level = some t at ht
    cases ht
    rw [child_slot v hX hu hx r.occ hb]
    exact ⟨enabled node d hn r hr w hw _,
      down_cells node node' d hn r r' hr hr' w w' hw hw' (v.same_child hX hu hx r.occ hb)⟩

theorem down_parent_enabled (s : Fin 16 × Route m) (hs : inherited s)
    (he : Placement.enabled w.1 s) :
    Placement.enabled w'.1 (downParentSlot s) ∧
      pathCells (placement node d hn) w s =
        pathCells (placement node' d hn) w' (downParentSlot s) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw s he
  subst s
  cases z with
  | inl a => exact (Nat.lt_irrefl 0 hs).elim
  | inr v =>
    rw [down_parent_slot v hX hu hx hs]
    exact ⟨enabled node' d hn r' hr' w' hw' _,
      down_cells node node' d hn r r' hr hr' w w' hw hw' (v.same_up hX hu hx hs)⟩

theorem down_child_iff (s : Fin 16 × Route m) (hs : continues s) :
    Placement.enabled w.1 (downChildSlot s) ↔ Placement.enabled w'.1 s := by
  obtain ⟨hi,_,hp⟩ := continues_child hs
  constructor
  · intro he
    rw [← hp]
    exact (down_parent_enabled node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hi he).1
  · exact fun he => (down_child_enabled node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hs he).1

theorem down_parent_iff (s : Fin 16 × Route m) (hs : inherited s) :
    Placement.enabled w.1 s ↔ Placement.fits s.2.1 (Route.level s.2) ∧
      Placement.enabled w'.1 (downParentSlot s) := by
  constructor
  · exact fun he => ⟨he.1,
      (down_parent_enabled node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hs he).1⟩
  rintro ⟨hf,he⟩
  obtain ⟨hc,hy⟩ := inherited_parent hs hf
  rw [← hy]
  exact (down_child_iff node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hc).mpr he

omit hr' hw' hX hu hx in
theorem pathCells_missing (s : Fin 16 × Route m) (he : ¬ Placement.enabled w.1 s) :
    pathCells (placement node d hn) w s = none := by
  have h : ∀ z, pathIndex colors r.X m u r.x z ≠ (s.1,Route.source s.2) := by
    intro z hz
    have hh : Paths.slot colors z = s :=
      Prod.ext (Prod.mk.inj hz).1 (Route.injective (Prod.mk.inj hz).2)
    exact he (hh ▸ enabled node d hn r hr w hw z)
  have hn' : (placement node d hn).block ω s.1 (Route.source s.2) = none := by
    change entries node ω s.1 (Route.source s.2) = none
    rw [entries,hr,Option.bind_some,allBlocks,blocks,put_other _ _ _ _ h]
    change grids r.cuts r.occ s.1 (Route.source s.2) = none
    rcases s with ⟨b,k,i|i⟩ <;> rfl
  rw [pathCells,hw,Placement.choose,EndpointMode.read_encode,decode_pack,Placement.entry,hn']
  rfl

/-- This covers absent requests and depths beyond the distance cutoff. -/
theorem down_cells_eq (s : Fin 16 × Route m) (hs : inherited s) :
    pathCells (placement node d hn) w s =
      if Placement.fits s.2.1 (Route.level s.2)
      then pathCells (placement node' d hn) w' (downParentSlot s) else none := by
  by_cases he : Placement.enabled w.1 s
  · rw [if_pos he.1]
    exact (down_parent_enabled node node' d hn r r' hr hr' w w' hw hw' hX hu hx _ hs he).2
  rw [pathCells_missing node d hn r hr w hw s he]
  split
  · rename_i hf
    apply Eq.symm
    apply pathCells_missing node' d hn r' hr' w' hw'
    exact fun hp => he ((down_parent_iff node node' d hn r r' hr hr' w w' hw hw'
      hX hu hx _ hs).mpr ⟨hf,hp⟩)
  rfl

end RankData.Cuts
end
end IntervalSums
