/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalWidths
public import IntervalSums.GramLegalMarksNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Geometry and distance of a verifying occurrence

An aligned threshold cannot still be pending once its full test depth
has been traversed. Thus the suffix on a verifying tuple remembers the
starting distance. The same calculation works for any occupied tuple
up to a window below the height under consideration.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Direct Enlarged
  Comparison.Pivot.Band Anchor.Subdivision.Witness Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}

namespace Tally

private theorem aligned {h a : ℕ} (i : Fin (perfect a).size) :
    2^(h-a) ∣ rankTest a h i := by
  let B : Marks.Block := ⟨fun _ => 0,0,0,0,2^h,le_rfl,
    fun _ _ _ _ _ => le_rfl,fun _ _ _ => ⟨le_rfl,by simp⟩⟩
  have hh := B.threshold_aligned (h := h) rfl a ((perfect a).orderAt 0 i + 1)
  rw [Marks.Block.threshold,Nat.add_sub_cancel_left] at hh
  exact hh

theorem carry_geometry {v : Choice P V k} {h j : ℕ} {i : Fin (perfect j).size}
    (hc : source h (src v) ∨ active id h (rankTest j h i) (src v)) :
    (src v).2 ≠ none ∧ level P V v ≤ h ∧ h-level P V v < j := by
  rcases hc with h₀|⟨a,hb,hp⟩
  · have he : level P V v = h := h₀.1
    have hu : 0 < (perfect j).size := Nat.zero_lt_of_lt i.isLt
    rw [perfect_size] at hu
    rw [he,Nat.sub_self]
    exact ⟨Option.isSome_iff_ne_none.mp h₀.2,le_rfl,Nat.pos_of_ne_zero fun hh => by simp [hh] at hu⟩
  exact ⟨by rw [hb]; simp,hp.1.le,pending_depth id h _ (aligned i) hp⟩

theorem verifier_geometry {v : Choice P V k} {h j : ℕ} {i : Fin (perfect j).size}
    (hv : verifies id h (rankTest j h i) v) :
    (src v).2 ≠ none ∧ level P V v ≤ h ∧ h-level P V v < j :=
  carry_geometry (v := v) hv.1

variable [DecidableEq (Choice P V k)]

theorem route_distance (R : RankData n V.H) (v : Choice P V k)
    {ω : Legal (TurnRead.base P V k)} (hv : labelled P V v ω)
    (hr : ∀ c, R.r c = TurnRead.rank ω.val c)
    (hk : m + Full.cap m ≤ k) {h : ℕ}
    (hl : level P V v ≤ h) (hu : h - level P V v ≤ m) (dir : Option Bool) :
    sourceDistance P V m v h dir = Site.range V.H m h (R.index h (src v).1.lo) dir := by
  cases dir with
  | none => rfl
  | some a =>
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hv.2
    have he := occupied_memory ω.property hv.1 hb
    rw [← hr] at he
    have hp : (src v).2 = some (Turns.memory k (R.index (level P V v) (src v).1.lo)) :=
      hb.trans (congrArg some he)
    have h₀ : h - (src v).1.level.val + Full.cap m ≤ k :=
      Nat.le_trans (Nat.add_le_add_right hu _) hk
    change distancesAt m id (src v) h (!a) = _
    rw [distancesAt,hp,Option.map_some,Option.getD_some,id_eq,ancestor_memory h₀]
    change lookup V.H m h (Turns.memory _ (R.index (level P V v) (src v).1.lo /
      2^(h-level P V v))) (!a) = _
    rw [← RankData.index_add,Nat.add_sub_of_le hl]
    rfl

end Tally

namespace PacketPlan

attribute [local instance] states labels eqU eqT
variable [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    (L : PacketPlan (k := k) P V μ hμ mode hn m M)

local notation "R₀" => projectedRanks L.proj
local notation "v₀" => L.proj.tuple

theorem route_distance (hk : m+Full.cap m ≤ k) {x : Flow.Tree L.T} (hx : L.system.Accepted x)
    {t : L.T} (ht : 0 < x.count t) (hx' : (src (v₀ t)).2 ≠ none)
    {h : ℕ} (hl : level P V (v₀ t) ≤ h) (hu : h-level P V (v₀ t) ≤ m) (dir : Option Bool) :
    sourceDistance P V m (v₀ t) h dir = Site.range V.H m h ((R₀ x).index h (src (v₀ t)).1.lo) dir := by
  let ω : Legal (TurnRead.base P V k) := ⟨_,L.proj.accepted hx⟩
  have hv : labelled P V (v₀ t) ω := ⟨Flow.Tree.positive_map _ ht,hx'⟩
  refine Tally.route_distance (R₀ x) (v₀ t) hv ?_ hk hl hu dir
  intro c
  rw [projectedRanks,dif_pos (L.proj.accepted hx)]
  rfl

theorem verifier_distance (hk : m+Full.cap m ≤ k) {x : Flow.Tree L.T} (hx : L.system.Accepted x)
    {t : L.T} (ht : 0 < x.count t) {h : ℕ} {d : Fin (Full.cap m)}
    {i : Fin (perfect (m-d.val/2)).size}
    (hv : verifies id h (rankTest (m-d.val/2) h i) (v₀ t)) (dir : Option Bool) :
    sourceDistance P V m (v₀ t) h dir = Site.range V.H m h ((R₀ x).index h (src (v₀ t)).1.lo) dir := by
  obtain ⟨hn,hl,hu⟩ := Tally.verifier_geometry hv
  exact L.route_distance hk hx ht hn hl (hu.le.trans (Nat.sub_le _ _)) dir

end PacketPlan

end
end IntervalSums.TurnRead.Physical.Build.Closed
