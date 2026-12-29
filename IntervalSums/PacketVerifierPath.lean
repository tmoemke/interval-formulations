/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending mark routes in a packet tree

A threshold strictly inside a child is aligned to the mark grid.
Consequently the child still has room for a verification slot. Each step
keeps the original endpoint cells and reads the child's restricted
transcript from the preceding packet.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n}  {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

private theorem rankTest_aligned {h a : ℕ} (i : Fin (perfect a).size) :
    2^(h-a) ∣ rankTest a h i := by
  let B : Marks.Block := ⟨fun _ => 0,0,0,0,2^h,le_rfl,
    fun _ _ _ _ _ => le_rfl,fun _ _ _ => ⟨le_rfl,by simp⟩⟩
  have hh := B.threshold_aligned (h := h) rfl a ((perfect a).orderAt 0 i + 1)
  rw [Marks.Block.threshold,Nat.add_sub_cancel_left] at hh
  exact hh

namespace Packet
variable (p : Packet P V hε hε' μ hμ weighted hn α raw W)

abbrev monitor := watch P V hε hε' μ hμ weighted hn α p.tuple p.context
abbrev height := level P V p.tuple

variable (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m))

def downSlot : Fin 16 × PatternRoles.Route m :=
  (b,⟨d,.inr ⟨min (h-p.height) m,by omega⟩⟩)

def descent := Placement.enabled p.context.1 (p.downSlot h b d)

def endpoints :=
  Cuts.pathCells (placement P V hε hε' p.tuple μ hμ weighted hn m) p.context (p.downSlot h b d)

abbrev routeIndex (he : p.descent h b d) : {s // Placement.enabled p.context.1 s} :=
  ⟨p.downSlot h b d,he⟩

abbrev carriesMark (i : Fin (perfect (m-d.val/2)).size) :=
  source h (src p.tuple) ∨ active id h (rankTest (m-d.val/2) h i) (src p.tuple)

theorem carries_depth {h : ℕ} {d : Fin (Full.cap m)}
    {i : Fin (perfect (m-d.val/2)).size} (hc : p.carriesMark h d i) :
    p.height ≤ h ∧ h-p.height < m-d.val/2 := by
  rcases hc with h₀|⟨a,_,hp⟩
  · have he : p.height = h := h₀.1
    have hu : 0 < (perfect (m-d.val/2)).size := Nat.zero_lt_of_lt i.isLt
    rw [perfect_size] at hu
    rw [he,Nat.sub_self]
    exact ⟨le_rfl,Nat.pos_of_ne_zero fun hh => by simp [hh] at hu⟩
  exact ⟨hp.1.le,pending_depth id h _ (rankTest_aligned i) hp⟩

theorem mark_mem {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)}
    (he : p.descent h b d) {i : Fin (perfect (m-d.val/2)).size} (hc : p.carriesMark h d i) :
    i ∈ (p.monitor.scope (p.routeIndex h b d he)).K := by
  obtain ⟨hh,hf⟩ := p.carries_depth hc
  change i ∈ verificationSet id (p.height + min (h-p.height) m) (m-d.val/2)
    p.height ((src p.tuple).2.getD (Turns.memory k 0))
  rw [min_eq_left (show h-p.height ≤ m by omega),Nat.add_sub_of_le hh]
  rcases hc with hs|⟨a,hb,hp⟩
  · rw [show p.height = h from hs.1,verification_start]; exact Finset.mem_univ _
  · rw [hb,Option.getD_some]
    exact (verification_mem id h _ hp.1 _ _).mpr hp

theorem down_continues {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)}
    {i : Fin (perfect (m-d.val/2)).size} (hc : p.carriesMark h d i) :
    Cuts.continues (p.downSlot h b d) :=
  ⟨_,rfl,(min_le_left _ _).trans_lt (p.carries_depth hc).2⟩

theorem next_slot (c : saved) (he : p.height = c.height + 1) (hh : p.height ≤ h) :
    Cuts.downChildSlot (p.downSlot h b d) = c.downSlot h b d := by
  have ha : min (min (h-p.height) m+1) m = min (h-c.height) m := by omega
  simp only [downSlot,Cuts.downChildSlot,ha]

/-- The selected child slot is read by restricting the parent transcript. -/
def restricts (c : saved) :=
  ∃ he : c.descent h b d,
    p.monitor.readAt c.monitor (p.downSlot h b d) (c.routeIndex h b d he) p.transcript =
      some (c.transcript (c.routeIndex h b d he))

theorem descend (c : saved) (he : p.height = c.height + 1)
    (hv : VerifierEdge p.location c.location) (hen : p.descent h b d)
    {i : Fin (perfect (m-d.val/2)).size} (hc : p.carriesMark h d i) :
    c.descent h b d ∧ c.endpoints h b d = p.endpoints h b d ∧ p.restricts h b d c := by
  have g : ∃ hf : Placement.enabled c.context.1 (Cuts.downChildSlot (p.downSlot h b d)),
      Cuts.pathCells (placement P V hε hε' c.tuple μ hμ weighted hn m) c.context
        (Cuts.downChildSlot (p.downSlot h b d)) = p.endpoints h b d ∧
      p.monitor.readAt c.monitor (p.downSlot h b d) ⟨_,hf⟩ p.transcript =
        some (c.transcript ⟨_,hf⟩) :=
    hv.down_step (p.down_continues hc) hen
  rw [p.next_slot h b d c he (p.carries_depth hc).1] at g
  obtain ⟨hf,ha,hr⟩ := g
  exact ⟨hf,ha,hf,hr⟩

end Packet

/-- Each link in the route is an actual occupied port of the same tree. -/
structure VerificationStep (T : Flow.Tree fullTuple) (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) (t u : fullTuple) : Prop where
  parent : 0 < T.count t
  child : 0 < T.count u
  edge : ∃ a : Bool, t.port (Wire.side a) = u.port .source
  height : t.2.2.2.2.height = u.2.2.2.2.height + 1
  carry : u.2.2.2.2.carriesMark h d i
  enabled : t.2.2.2.2.descent h b d
  cells : u.2.2.2.2.endpoints h b d = t.2.2.2.2.endpoints h b d
  read : t.2.2.2.2.restricts h b d u.2.2.2.2

namespace VerifierTree
variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

variable {h : ℕ} {b : Fin 16} {d : Fin (Full.cap m)} {i : Fin (perfect (m-d.val/2)).size}

include H

set_option maxHeartbeats 600000 in
theorem next (t : fullTuple) (ht : 0 < T.count t)
    (hen : t.2.2.2.2.descent h b d) (hc : t.2.2.2.2.carriesMark h d i)
    (hf : Comparison.Pivot.Band.Route.onward G₀
      (active id h (rankTest (m-d.val/2) h i)) t.2.2.2.2.tuple) :
    ∃ u, VerificationStep T h b d i t u ∧
      (src t.2.2.2.2.tuple).1.lo.val ≤ (src u.2.2.2.2.tuple).1.lo.val ∧
      (src u.2.2.2.2.tuple).1.hi.val ≤ (src t.2.2.2.2.tuple).1.hi.val := by
  have hport : ∃ a : Bool, ∃ v, (G₀).port t.2.2.2.2.tuple (Wire.side a) = some v ∧
      active id h (rankTest (m-d.val/2) h i) v := by
    rcases hf with hl|hr
    · exact ⟨false,hl⟩
    · exact ⟨true,hr⟩
  obtain ⟨a,v,hev,ha⟩ := hport
  obtain ⟨u,hu,he,hs⟩ := H.follow t ht a v hev
  subst v
  obtain ⟨x,hw⟩ := H.witness t ht
  obtain ⟨_,hw'⟩ := H.witness u hu
  have hl : (src u.2.2.2.2.tuple).2 ≠ none := by
    obtain ⟨_,hh,_⟩ := ha
    rw [hh]
    simp
  have hx := (TurnRead.exact P V k hε hε' x.1.property x.2).choose_spec
  obtain ⟨_,hh,hl₁,hl₂⟩ :=
    (Schedule.occupied (carries k) hx.1.2 hw.occurs (hw.join_child hw' a he)).1 hl
  obtain ⟨_,hcell,hread⟩ := t.2.2.2.2.descend h b d u.2.2.2.2 hh
    (hw.join_verifier hw' a he hl) hen hc
  exact ⟨u,⟨ht,hu,⟨a,he⟩,hh,Or.inr ha,hen,hcell,hread⟩,hl₁,hl₂⟩

/-- Descend only while a physical child carries the strict test. The
terminal packet remains in the same source interval. -/
theorem finish (t : fullTuple) (ht : 0 < T.count t)
    (hen : t.2.2.2.2.descent h b d) (hc : t.2.2.2.2.carriesMark h d i) :
    ∃ u, 0 < T.count u ∧ Relation.ReflTransGen (VerificationStep T h b d i) t u ∧
      u.2.2.2.2.descent h b d ∧ u.2.2.2.2.endpoints h b d = t.2.2.2.2.endpoints h b d ∧
      (src t.2.2.2.2.tuple).1.lo.val ≤ (src u.2.2.2.2.tuple).1.lo.val ∧
      (src u.2.2.2.2.tuple).1.hi.val ≤ (src t.2.2.2.2.tuple).1.hi.val ∧
      verifies id h (rankTest (m-d.val/2) h i) u.2.2.2.2.tuple := by
  generalize he : t.2.2.2.2.height = e
  induction e using Nat.strong_induction_on generalizing t with
  | ind e ih =>
    by_cases hf : Comparison.Pivot.Band.Route.onward G₀
        (active id h (rankTest (m-d.val/2) h i)) t.2.2.2.2.tuple
    · obtain ⟨v,hv,hl,hr⟩ := H.next t ht hen hc hf
      have hh : v.2.2.2.2.height < e := by rw [← he,hv.height]; omega
      obtain ⟨u,hu,hp,hue,hs,hl',hr',hf'⟩ := ih _ hh v hv.child hv.read.choose hv.carry rfl
      exact ⟨u,hu,hp.head hv,hue,hs.trans hv.cells,hl.trans hl',hr'.trans hr,hf'⟩
    exact ⟨t,ht,.refl,hen,rfl,le_rfl,le_rfl,hc,hf⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
