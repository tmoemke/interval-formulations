/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalArmOwner
public import IntervalSums.GramLegalArmBits
public import IntervalSums.GramLegalParent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport along the entire path to the meeting block

Fix a cut in the starting tuple. At every height the tuple on our path
owns this cut. Its low bit agrees with the prescribed direction of the
arm. Thus the slot is active precisely when the next slot is active,
and their scales agree in that case. Uniqueness of the owner identifies
the last tuple with the proposed meeting tuple.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Decorated RankData

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

namespace PacketExperiment

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "plan" => e.withKeys.plan
local notation "v₀" => (plan).proj.tuple
local notation "place" => fun t => legalPlacement (k := k) P V μ hμ mode hn m (v₀ t)
local notation "active" => fun t => Placement.enabled (e.savedKey t).1
local notation "scales" => fun t => Cuts.pathScales ((place) t) (e.savedKey t)

open RankData.Cuts

theorem saved_path (hk : 0 < k) {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x)
    (hw : Witnessed (plan).draws x) {u : ℕ} (d : Fin (Full.cap m)) (a b : Bool)
    (c : Fin (n+1)) (hr : Shift.Records V.H u (Full.cap m)
      ((legalRanks P V (k := k) ⟨_,(plan).proj.accepted hx⟩).index u c * 2^u) (!a) d.val)
    {p : (plan).T} (hp : 0 < x.count p) (ho : Tally.owns (v₀ p) (u+d.val) c)
    {t : (plan).T} (ht : 0 < x.count t) (i : ℕ) (hi : i ≤ d.val)
    (ha : Tally.owns (v₀ t) (u+i) c) :
    ((active) t (armSlot d a b i hi) ↔ (active) p (armSlot d a b d.val le_rfl)) ∧
    ((active) t (armSlot d a b i hi) →
      (scales) t (armSlot d a b i hi) = (scales) p (armSlot d a b d.val le_rfl)) := by
  let ω : Legal (TurnRead.base P V k) := ⟨_,(plan).proj.accepted hx⟩
  have hc (z) (hz : 0 < x.count z) : 0 < ω.val.count (v₀ z) := Flow.Tree.positive_map _ hz
  generalize he : d.val - i = l
  induction l using Nat.strong_induction_on generalizing t i with
  | ind l ih =>
    rcases hi.lt_or_eq with h|h
    · have hlt : level P V (v₀ t) < V.H+1 := by
        rw [ha.2.1]
        exact lt_of_lt_of_le (Nat.add_lt_add_left h _) hr.2.2.1
      obtain ⟨q,hq,⟨j,hj⟩,hch,hoq⟩ := e.parent_exists hx ht ha.1 hlt
      have hh := ha.ascend (ω := ω) (hc t ht) (hc q hq) hoq
      obtain ⟨h₁,h₂⟩ := ih (d.val - (i+1)) (by omega) hq (i+1) h hh rfl
      obtain ⟨h₃,h₄⟩ := e.saved_arm hk hw hq ht j hj hch ha.1
      have hbit := ha.bit (ω := ω) hk (hc t ht)
      rw [RankData.index_add] at hbit
      have hb := hbit.trans (Tally.arm_bit d a b hr i h)
      have hs : beforeMeeting (armSlot d a b i hi) := h
      have hen := h₃.parent _ hs
      rw [up_armSlot d a b i h,and_iff_left hb] at hen
      refine ⟨hen.trans h₁,fun hact => ?_⟩
      have hs' := h₄ _ hs hact
      rw [up_armSlot d a b i h] at hs'
      exact hs'.trans (h₂ (hen.mp hact))
    subst i
    have eq := e.owner_unique hx ht hp ha ho
    subst t
    exact ⟨Iff.rfl,fun _ => rfl⟩

theorem saved_endpoint (hk : Full.cap m ≤ k) {x : Flow.Tree (plan).T}
    (hx : (plan).system.Accepted x) (hw : Witnessed (plan).draws x)
    {u : ℕ} (d : Fin (Full.cap m)) (a b : Bool) (hd : 0 < d.val)
    {t : (plan).T} (ht : 0 < x.count t) (hl : (src (v₀ t)).2 ≠ none)
    (hu : level P V (v₀ t) = u)
    (hdist : sourceDistance P V m (v₀ t) (level P V (v₀ t)) (some a) = d)
    {p : (plan).T} (hp : 0 < x.count p) (ho : Tally.owns (v₀ p) (u+d.val) (src (v₀ t)).1.lo) :
    ((active) t (armSlot d a b 0 (Nat.zero_le _)) ↔ (active) p (armSlot d a b d.val le_rfl)) ∧
    ((active) t (armSlot d a b 0 (Nat.zero_le _)) →
      (scales) t (armSlot d a b 0 (Nat.zero_le _)) = (scales) p (armSlot d a b d.val le_rfl)) := by
  let ω : Legal (TurnRead.base P V k) := ⟨_,(plan).proj.accepted hx⟩
  have hv : labelled P V (v₀ t) ω := ⟨Flow.Tree.positive_map _ ht,hl⟩
  have hr := Tally.distance_record hv hk hu d a hdist hd
  have hown := (Tally.owns_iff (legalRanks P V ω) hv (fun _ => rfl) hu (src (v₀ t)).1.lo).mpr rfl
  exact e.saved_path (by unfold Full.cap at hk; omega) hx hw d a b _ hr hp ho ht 0 (Nat.zero_le _) hown

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
