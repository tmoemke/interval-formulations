/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalVerifier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifier membership at each owner of the low cut

Starting with the verifier, follow parent edges until the requested
height. A pending threshold at a child forces the parent to be either
pending or the source. Ownership of the verifier's low cut is preserved
along the same path. Uniqueness of its owner identifies the endpoint
with any positive tuple specified by that cut and height.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Direct Enlarged
  Comparison.Pivot.Band Anchor.Subdivision.Witness Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}

namespace Tally

private theorem onward_of_child {U T : Type} (G : System U T) (a : U → Prop)
    {p : T} {v : U} (hc : (G.kids p).Has v) (ha : a v) :
    Comparison.Pivot.Band.Route.onward G a p := by
  cases he : G.kids p with
  | leaf => rw [he] at hc; exact hc.elim
  | unary w =>
    rw [he] at hc
    exact .inl ⟨v,by simp [System.port,he,show w = v from hc],ha⟩
  | split w z =>
    rw [he] at hc
    rcases hc with hw|hz
    · exact .inl ⟨v,by simp [System.port,he,hw],ha⟩
    exact .inr ⟨v,by simp [System.port,he,hz],ha⟩

theorem carry_parent {v p : Choice P V k} {h z : ℕ}
    (hc : (kids p).Has (src v)) (ha : active id h z (src v)) :
    source h (src p) ∨ active id h z (src p) := by
  have he := onward_of_child (TurnRead.base P V k) (active id h z) (p := p) hc ha
  rcases (branching id h z (Flow.TreeGram.Automaton.turn_tracks k) p).1 he with hs|⟨u,hu,hu'⟩
  · exact .inl hs
  rw [← Option.some.inj hu] at hu'
  exact .inr hu'

theorem carry_mem {v : Choice P V k} {h : ℕ} {d : Fin (Full.cap m)}
    {i : Fin (perfect (m-d.val/2)).size}
    (hc : source h (src v) ∨ active id h (rankTest (m-d.val/2) h i) (src v))
    (b : Fin 16) (w : Key n m M) (he : Placement.enabled w.1 (markSlot h b d v)) :
    i ∈ ((routing P V v w).scope ⟨markSlot h b d v,he⟩).K := by
  obtain ⟨_,hh,hf⟩ := carry_geometry (v := v) hc
  change i ∈ verificationSet id (level P V v + min (h-level P V v) m) (m-d.val/2)
    (level P V v) ((src v).2.getD (Turns.memory k 0))
  rw [min_eq_left (show h-level P V v ≤ m by omega),Nat.add_sub_of_le hh]
  rcases hc with hs|⟨a,hb,hp⟩
  · rw [show level P V v = h from hs.1,verification_start]
    exact Finset.mem_univ _
  · rw [hb,Option.getD_some]
    exact (verification_mem id h _ hp.1 _ _).mpr hp

end Tally

namespace PacketExperiment

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values
attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}
    [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "plan" => e.withKeys.plan
local notation "v₀" => (plan).proj.tuple

theorem owner_carries {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x)
    {t : (plan).T} (ht : 0 < x.count t) {h z : ℕ}
    (hv : verifies id h z (v₀ t)) {p : (plan).T} (hp : 0 < x.count p)
    {u : ℕ} (ho : Tally.owns (v₀ p) u (src (v₀ t)).1.lo)
    (hl : level P V (v₀ t) ≤ u) (hu : u ≤ h) :
    source h (src (v₀ p)) ∨ active id h z (src (v₀ p)) := by
  let ω : Legal (TurnRead.base P V k) := ⟨_,(plan).proj.accepted hx⟩
  have hc (q) (hq : 0 < x.count q) : 0 < ω.val.count (v₀ q) := Flow.Tree.positive_map _ hq
  have hb : u ≤ V.H+1 := by
    rw [← ho.2.1]
    exact Nat.le_of_lt_succ (src (v₀ p)).1.level.isLt
  have step (q : (plan).T) (hq : 0 < x.count q)
      (ha : Tally.owns (v₀ q) (level P V (v₀ q)) (src (v₀ t)).1.lo)
      (hqu : level P V (v₀ q) ≤ u)
      (hr : source h (src (v₀ q)) ∨ active id h z (src (v₀ q))) :
      source h (src (v₀ p)) ∨ active id h z (src (v₀ p)) := by
    generalize he : u - level P V (v₀ q) = l
    induction l using Nat.strong_induction_on generalizing q with
    | ind l ih =>
      rcases hqu.lt_or_eq with hlt|heq
      · have hp' : active id h z (src (v₀ q)) :=
          hr.resolve_left (fun hs => (hlt.trans_le hu).ne hs.1)
        obtain ⟨r,hr',_,hk,hor⟩ := e.parent_exists hx hq ha.1 (hlt.trans_le hb)
        have hown := ha.ascend (ω := ω) (hc q hq) (hc r hr') hor
        have eq := hor.2.1
        rw [← eq] at hown
        exact ih (u - level P V (v₀ r)) (by omega) r hr' hown (by omega)
          (Tally.carry_parent hk hp') rfl
      rw [heq] at ha
      have eq := e.owner_unique hx hq hp ha ho
      exact eq ▸ hr
  have hn : (src (v₀ t)).2 ≠ none := by
    rcases hv.1 with hs|⟨_,h₁,_⟩
    · exact Option.isSome_iff_ne_none.mp hs.2
    rw [h₁]; simp
  have lab : labelled P V (v₀ t) ω := ⟨hc t ht,hn⟩
  have own := (Tally.owns_iff (legalRanks P V ω) lab (fun _ => rfl) rfl (src (v₀ t)).1.lo).mpr rfl
  exact step t ht own hl hv.1

theorem verifier_mem {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x)
    {t : (plan).T} (ht : 0 < x.count t) {h : ℕ} {d : Fin (Full.cap m)}
    {i : Fin (perfect (m-d.val/2)).size}
    (hv : verifies id h (rankTest (m-d.val/2) h i) (v₀ t))
    {p : (plan).T} (hp : 0 < x.count p) {u : ℕ}
    (ho : Tally.owns (v₀ p) u (src (v₀ t)).1.lo)
    (hl : level P V (v₀ t) ≤ u) (hu : u ≤ h) (b : Fin 16) (w : Key n m M)
    (he : Placement.enabled w.1 (markSlot h b d (v₀ p))) :
    i ∈ ((routing P V (v₀ p) w).scope ⟨markSlot h b d (v₀ p),he⟩).K :=
  Tally.carry_mem (e.owner_carries hx ht hv hp ho hl hu) b w he

end PacketExperiment

end
end IntervalSums.TurnRead.Physical.Build.Closed
