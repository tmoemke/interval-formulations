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
# Locating both ends of a sampled verification arm

Below the meeting an arm cannot terminate at the root. In the opposite
direction the arm specifies a parity, and a physical cut in the required
child proves that the indicated child really occurs. This includes unary
rules whose only occupied child is on the right.
-/
namespace IntervalSums
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem Flow.System.Valid.incoming {U V : Type} {G : System U V} [DecidableEq V]
    {s : U} {T : Flow.Tree V} (h : G.Valid s T) {t : V} (ht : 0 < T.count t) :
    t = T.top ∨ ∃ u, 0 < T.count u ∧ ∃ b : Bool, G.port u (Wire.side b) = G.port t .source := by
  induction h with
  | leaf a _ => exact .inl (Flow.Tree.count_leaf_pos.mp ht).symm
  | @unary a v e y hy ih =>
    rcases Flow.Tree.count_unary_pos.mp ht with rfl|hp
    · exact .inl rfl
    right
    rcases ih hp with rfl|⟨u,hu,h⟩
    · exact ⟨a,Flow.Tree.count_top_pos (.unary a y),false,by simp [Wire.side,port,e,hy.top]⟩
    exact ⟨u,Flow.Tree.count_unary_pos.mpr (.inr hu),h⟩
  | @split a v w e y z hy hz ih jh =>
    rcases Flow.Tree.count_split_pos.mp ht with rfl|hp|hp
    · exact .inl rfl
    · right
      rcases ih hp with rfl|⟨u,hu,h⟩
      · exact ⟨a,Flow.Tree.count_top_pos (.split a y z),false,by simp [Wire.side,port,e,hy.top]⟩
      exact ⟨u,Flow.Tree.count_split_pos.mpr (.inr (.inl hu)),h⟩
    right
    rcases jh hp with rfl|⟨u,hu,h⟩
    · exact ⟨a,Flow.Tree.count_top_pos (.split a y z),true,by simp [Wire.side,port,e,hz.top]⟩
    exact ⟨u,Flow.Tree.count_split_pos.mpr (.inr (.inr hu)),h⟩

theorem Decorated.child_at_cut {n H D : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    (v : Tuple P X δ H D W) (hl : 0 < (src v).1.level.val) (i : Fin (n+1))
    (hi : (src v).1.lo.val ≤ i.val ∧ i.val ≤ (src v).1.hi.val) :
    ∃ b : Bool, ∃ u, (grammar P X δ H D W).port v (Wire.side b) = some u ∧
      u.1.lo.val ≤ i.val ∧ i.val ≤ u.1.hi.val := by
  obtain ⟨⟨⟨⟨s,a,c⟩,hr⟩,z,p,q⟩,hx⟩ := v
  change Ordinary.Rule _ _ _ s a c at hr
  change 0 < s.level.val at hl
  change s.lo.val ≤ i.val ∧ i.val ≤ s.hi.val at hi
  cases hr with
  | stop h | step _ _ _ h => exact (hl.ne' h).elim
  | left v _ l r | right v _ l r =>
    exact ⟨false,(v,p),rfl,by simpa only [l,r] using hi⟩
  | split j a v w _ _ l r j₁ j₂ =>
    by_cases h : i.val ≤ j.val
    · exact ⟨false,(v,p),rfl,by simp [l,j₁,hi.1,h]⟩
    exact ⟨true,(w,q),rfl,by simp [r,j₂,hi.2]; omega⟩

namespace RankData.Cuts

variable {n H m u x : ℕ} {X : RankData n H} (a : X.Arm m u x)

theorem below_root (ht : a.t < a.k.val) : u ≠ H+1 := by
  intro e
  have f {i : ℕ} (hi : i ∈ X.occupied a.h) : i/2^a.t = 0 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    rw [← X.index_add,a.height,e,X.root_index]
  exact a.separate _ ht ((f a.left_mem).trans (f a.right_mem).symm)

theorem lower_mem (ht : 0 < a.t) : a.lower ∈ X.occupied (u-1) := by
  rw [show u-1 = a.h+(a.t-1) by have := a.height; omega,Arm.lower]
  split
  · exact X.ancestor_mem a.right_mem _
  exact X.ancestor_mem a.left_mem _

def armSlot (d : Fin (Full.cap m)) (r b : Bool) (i : ℕ) (hi : i ≤ d.val) :
    Fin 16 × Route m :=
  (colors (Arm.colors (r,b)),⟨d,.inl ⟨i,by omega⟩⟩)

theorem up_armSlot (d : Fin (Full.cap m)) (r b : Bool) (i : ℕ) (hi : i < d.val) :
    upSlot (armSlot d r b i hi.le) = armSlot d r b (i+1) hi := by
  simp only [armSlot,upSlot,min_eq_left (show i+1 ≤ d.val from hi)]

theorem armSlot_bit (d : Fin (Full.cap m)) (r b : Bool) (i : ℕ) (hi : i ≤ d.val) :
    armBit (armSlot d r b i hi) = if i = d.val then r.toNat else (!r).toNat := by
  let c := Arm.colors (r,b)
  have hc : Arm.colors.symm ⟨c.val%4,Nat.mod_lt _ (by decide)⟩ = (r,b) := by
    rw [show (⟨c.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = c from
      Fin.ext (Nat.mod_eq_of_lt c.isLt)]
    exact Arm.colors.symm_apply_apply _
  change (if atMeeting (armSlot d r b i hi) then (Arm.colors.symm ⟨c.val%4,_⟩).1.toNat
    else (!(Arm.colors.symm ⟨c.val%4,_⟩).1).toNat) = _
  rw [hc]
  simp only [show atMeeting (armSlot d r b i hi) ↔ i = d.val from Iff.rfl]

theorem other_armSlot (d : Fin (Full.cap m)) (r b : Bool) (i : ℕ) (hi : i ≤ d.val) :
    otherSlot (armSlot d r b i hi) = armSlot d (!r) b i hi := by
  let c := Arm.colors (r,b)
  have hc : Arm.colors.symm ⟨c.val%4,Nat.mod_lt _ (by decide)⟩ = (r,b) := by
    rw [show (⟨c.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = c from
      Fin.ext (Nat.mod_eq_of_lt c.isLt)]
    exact Arm.colors.symm_apply_apply _
  change (colors (Arm.colors (!(Arm.colors.symm ⟨c.val%4,_⟩).1,
    (Arm.colors.symm ⟨c.val%4,_⟩).2)),(armSlot d r b i hi).2) = _
  rw [hc]
  rfl

theorem switch_source (d : Fin (Full.cap m)) (b : Bool) :
    switchDownSlot d b = sourceSlot d (some b) := by cases b <;> rfl

end RankData.Cuts
end
end IntervalSums
