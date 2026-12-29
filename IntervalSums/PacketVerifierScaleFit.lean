/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierSingleton
public import IntervalSums.PacketVerifierScales

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the common scale from two endpoint observations

The source occurrence knows the true length of the source. The target
occurrence knows the true length of the target. Equality of both header
exponents identifies their common scale, even if neither local sample
has the two correct lengths at once.
-/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem Grid.exponent_max (x y : ℝ) :
    Grid.exponent (max x y) = max (Grid.exponent x) (Grid.exponent y) := by
  have hm : Monotone Grid.exponent := by
    intro x y h
    apply Nat.find_min'
    exact h.trans (Grid.span_le_width _)
  exact hm.map_max

theorem RankData.Cuts.join_scales {B D B' D' : Marks.Block} {T : ℕ → ℝ}
    (h : blockScales B D' T = blockScales B' D T) :
    blockScales B D' T = blockScales B D T := by
  simp only [blockScales,Prod.mk.injEq,IntervalSums.Grid.exponent_max] at h ⊢
  exact ⟨trivial,h.2.trans (by rw [h.1])⟩

namespace Upper.NamedKey.GridFit.Origin
variable {m M : ℕ} {k : Fin (Full.cap m)} (A B : Origin M Unit k)
    (p : Policy)

theorem vector_same (hh : A.H = B.H) (hz : A.z () = B.z ()) (hs : A.seed = B.seed) :
    A.vector p () = B.vector p () := by
  refine from_header A B p (A.hz ()) _ hh hz ?_
  unfold On
  rw [← (A.W ()).scale,← hs]
  intro F
  rw [Anchor.Subdivision.Witness.unique F (A.W ())]

end Upper.NamedKey.GridFit.Origin

namespace Upper.NamedKey.ExpandedPositions.Heights
variable {n H m M : ℕ} {I : Type} [Fintype I] (d : Heights n I H)
  (h : ℕ) {B C E : Marks.Block} (k : Fin (Full.cap m))

theorem pairVector_same (seed : PhysicalSeeds m M) (α : I → ℝ) (dir : Option Bool)
    (he : Cuts.blockScales B C (d.T h) = Cuts.blockScales B E (d.T h)) :
    d.pairVector h B C k seed α dir = d.pairVector h B E k seed α dir := by
  have hs := congrArg Prod.snd he
  simp only [Cuts.blockScales] at hs
  have hp : d.pairPolicy h B C k M α dir = d.pairPolicy h B E k M α dir := by
    simp only [pairPolicy,Cuts.blockCells,ShortHeader.absolute,IntervalSums.Grid.width,hs]
  rw [pairVector,pairVector,hp]
  refine Origin.vector_same _ _ _ ?_ rfl rfl
  change (ShortHeader.absolute M (k,0,0) (d.T h B.lo) (d.T h (B.hi+1))
      (max (d.T h (B.hi+1) - d.T h B.lo) (d.T h (C.hi+1) - d.T h C.lo))).physical M =
    (ShortHeader.absolute M (k,0,0) (d.T h B.lo) (d.T h (B.hi+1))
      (max (d.T h (B.hi+1) - d.T h B.lo) (d.T h (E.hi+1) - d.T h E.lo))).physical M
  simp only [ShortHeader.View.physical,ShortHeader.absolute,IntervalSums.Grid.width,hs]

end Upper.NamedKey.ExpandedPositions.Heights

namespace RankData.Cuts
variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}
    (node : Ω → Option (Realized n H m u C))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

/-- The arm terminates at the opposite side from the source. -/
def receiving (k : Fin (Full.cap m)) (side : Bool) : Fin 16 × Route m :=
  (colors (Arm.colors (!side,side)),⟨k,.inl ⟨0,by exact Nat.add_pos_left (Nat.zero_lt_succ 0) _⟩⟩)

include hr hw

theorem target_scales (k : Fin (Full.cap m)) (side : Bool)
    (he : Placement.enabled w.1 (receiving k side))
    (B : Marks.Block) (hlo : B.lo = C.lo) (hhi : B.hi + 1 = C.hi) :
    ∃ B', pathScales (placement node d hn) w (receiving k side) =
      some (blockScales B' B (d.T u)) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw _ he
  cases z with
  | inr v =>
    have he : some v.level = none := congrArg (fun s : Fin 16 × Route m => Route.level s.2) hz
    contradiction
  | inl a =>
    have hrb : (a.right,a.sourceRight) = (!side,side) :=
      Arm.colors.injective (colors.injective (congrArg Prod.fst hz))
    have ht : a.t = 0 := congrArg (fun s : Fin 16 × Route m => Sum.elim Fin.val Fin.val s.2.2) hz
    have hu : a.h = u := by simpa [ht] using a.height
    have h₀ : levelAt u (Route.source (Paths.slot colors (.inl a)).2) = u :=
      (arm_level a).trans hu
    have hb : (pathBlock colors r.cuts (.inl a)).target = r.X.block u r.x := by
      change (if a.sourceRight then r.X.block a.h a.i else r.X.block a.h (a.i+1)) = _
      rw [hu]
      have h := a.node
      rw [ht,(Prod.mk.inj hrb).1] at h
      rw [(Prod.mk.inj hrb).2]
      cases side <;> simp at h ⊢ <;> rw [h]
    have hh : B.hi = (r.X.block u r.x).hi := Nat.succ.inj (hhi.trans r.cuts.right)
    refine ⟨(pathBlock colors r.cuts (.inl a)).source,?_⟩
    rw [← hz,pathScales_eq node d hn r hr w hw (.inl a),h₀,hb]
    simp only [blockScales,hlo,r.cuts.left,hh]

theorem source_scales (k : Fin (Full.cap m)) (side : Bool)
    (he : Placement.enabled w.1 (switchDownSlot k side))
    (B : Marks.Block) (hlo : B.lo = C.lo) (hhi : B.hi + 1 = C.hi) :
    ∃ y, y ∈ r.X.occupied u ∧ (y = r.x ∨ y+1 = r.x ∨ r.x+1 = y) ∧
      direction r.x y = some side ∧
      pathScales (placement node d hn) w (switchDownSlot k side) =
        some (blockScales B (r.X.block u y) (d.T u)) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw _ he
  cases z with
  | inl a =>
    have he : none = some (0 : Fin (m+1)) := congrArg (fun s : Fin 16 × Route m => Route.level s.2) hz
    contradiction
  | inr v =>
    have ht : v.depth = 0 :=
      congrArg (fun s : Fin 16 × Route m => Sum.elim Fin.val Fin.val s.2.2) hz
    have h₀ : levelAt u (Route.source (Paths.slot colors (.inr v)).2) = u := by
      change u + v.depth = u
      rw [ht,Nat.add_zero]
    have hv : v.source = r.x := by simpa [ht] using v.ancestor
    have hd := pathDir_down v
    rw [hz,hv] at hd
    have hh : B.hi = (r.X.block u r.x).hi := Nat.succ.inj (hhi.trans r.cuts.right)
    refine ⟨v.target,by simpa [ht] using v.occupied,by simpa only [hv] using v.near,
      hd.symm.trans (by cases side <;> rfl),?_⟩
    obtain ⟨hs,hg⟩ := down_blocks r.cuts v
    rw [← hz,pathScales_eq node d hn r hr w hw (.inr v),h₀,hs,hg]
    simp only [blockScales,hlo,r.cuts.left,hh,Visit.src,Visit.dst,ht,Nat.add_zero,hv]

end RankData.Cuts
end
end IntervalSums
