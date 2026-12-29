/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPolicyOpposite
public import IntervalSums.PacketVerifierCells
public import IntervalSums.PacketIncidenceMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The cost of the comparison policies

A granted policy incidence has its own anchor in the source interval.
Only one distance is charged per orientation. A given incidence can
contribute to the singleton and to one of the two neighboring policies.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

open Finset Comparison.Pivot.Band.MarkRoute
attribute [local instance] Policy.fin

local notation "coords" => heights P V μ hμ weighted

namespace Packet
variable {mode : EndpointMode}

def policyCost (p : Packet P V hε hε' μ hμ mode hn α raw W) (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m)) : ℝ :=
  if source h (src p.tuple) ∧ sourceDistance P V m p.tuple h dir = d ∧
      p.descent h (Cuts.sourceColor dir) d then
    Grid.total ((heights P V μ hμ mode).policy h α dir (p.endpoints h (Cuts.sourceColor dir) d)).α /
      (2:ℝ)^(m-d.val/2)
  else 0

theorem policyCost_nonneg (p : Packet P V hε hε' μ hμ mode hn α raw W) (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m)) :
    0 ≤ p.policyCost h dir d := by
  unfold policyCost
  split
  · exact div_nonneg (Grid.total_nonneg _) (by positivity)
  exact le_rfl

def policyBudget (p : Packet P V hε hε' μ hμ mode hn α raw W) : ℝ :=
  ∑ h : Fin (V.H+2), ∑ dir, ∑ d, p.policyCost h.val dir d

theorem budget_directions (p : Packet P V hε hε' μ hμ mode hn α raw W) :
    p.policyBudget = ∑ dir, p.policyCost p.height dir
      (sourceDistance P V m p.tuple p.height dir) := by
  rw [policyBudget,sum_eq_single_of_mem (src p.tuple).1.level (mem_univ _)]
  · refine sum_congr rfl fun dir _ => sum_eq_single_of_mem _ (mem_univ _) ?_
    intro d _ hd
    exact if_neg fun h => hd h.2.1.symm
  intro h _ hh
  refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
  exact if_neg fun e => hh (Fin.ext e.1.1.symm)

end Packet

def policyAnchor (P : Instance n A S I Z) (j : I × Bool) :=
  if j.2 then (P.query j.1).b else (P.query j.1).a

def anchorFee (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
    (m : ℕ) (v : Choice P V k) (j : I × Bool) : ℝ :=
  let h := (Scale.levels P V).height j.1
  observe (localRead id h (policyAnchor P j).val
    (fun u => Turns.fee V.H h (Full.cap m) u (2^m))) v

theorem anchorFee_nonneg (m : ℕ) (v : Choice P V k) (j : I × Bool) :
    0 ≤ anchorFee P V m v j := by
  unfold anchorFee observe localRead
  dsimp only
  split
  · exact le_rfl
  · split
    · exact Shift.penalty_nonneg _ _ _ _ (by positivity)
    exact le_rfl

private theorem scale_res (m i : ℕ) :
    36 / (2:ℝ)^(m-i) ≤ 36 * (2:ℝ)^i / 2^m := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)

theorem distance_fee (v : Choice P V k) {b : Fin (2^k)} (hb : (src v).2 = some b)
    (dir : Option Bool) (d : Fin (Full.cap m)) (hd : sourceDistance P V m v (level P V v) dir = d) :
    36 / (2:ℝ)^(m-d.val/2) ≤ Turns.fee V.H (level P V v) (Full.cap m)
      (Turns.memory _ b.val) (2^m) := by
  refine (scale_res m (d.val/2)).trans (Shift.le_penalty (by positivity) ?_)
  subst d
  cases dir with
  | none => exact Or.inl rfl
  | some a =>
    have e : sourceDistance P V m v (level P V v) (some a) =
        lookup V.H m (level P V v) (Turns.memory _ b.val) (!a) := by
      rw [sourceDistance,distances,distancesAt,hb,Option.map_some,Option.getD_some,level,
        Nat.sub_self,id_eq,ancestor,pow_zero,Nat.div_one]
    rw [e]
    exact (lookup_sound V.H (level P V v) m (Turns.memory _ b.val) (!a)).imp_right
      (fun hr => ⟨!a,hr⟩)

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

theorem source_cells (ht : 0 < T.count t) (dir : Option Bool) (d : Fin (Full.cap m))
    (hen : (pkg).descent (pkg).height (Cuts.sourceColor dir) d) :
    ∃ B, (pkg).endpoints (pkg).height (Cuts.sourceColor dir) d =
      some (Cuts.blockCells weighted (pkg).height (H.block t) B ((coords).T (pkg).height) d M) := by
  obtain ⟨_,hw⟩ := H.witness t ht
  have hl := hw.labeled hen
  unfold Packet.endpoints
  unfold Packet.descent at hen
  rw [Packet.source_slot] at hen ⊢
  cases dir with
  | none => exact ⟨_,H.singleton_cells t ht hl d⟩
  | some a =>
    rw [← Cuts.switch_source] at hen ⊢
    obtain ⟨B,_,he⟩ := H.source_down_cells t ht d a hen
    exact ⟨B,he⟩

theorem incidence_bounds (ht : 0 < T.count t) (dir : Option Bool) (d : Fin (Full.cap m))
    (hen : (pkg).descent (pkg).height (Cuts.sourceColor dir) d)
    (j : I × Bool)
    (hj : ((coords).policy (pkg).height α dir
      ((pkg).endpoints (pkg).height (Cuts.sourceColor dir) d)).α j ≠ 0) :
    (Scale.levels P V).height j.1 = (pkg).height ∧ (dir = none ∨ dir = some j.2) ∧
      (src (pkg).tuple).1.lo.val ≤ (policyAnchor P j).val ∧
      (policyAnchor P j).val ≤ (src (pkg).tuple).1.hi.val := by
  obtain ⟨_,hw⟩ := H.witness t ht
  obtain ⟨hl,hh⟩ := H.block_bounds t ht (hw.labeled hen)
  obtain ⟨B,hB⟩ := H.source_cells ht dir d hen
  rw [hB] at hj
  let D := coords
  let h := (pkg).height
  let S := H.block t
  let g := max (D.T h (S.hi+1) - D.T h S.lo) (D.T h (B.hi+1) - D.T h B.lo)
  have hc := ShortHeader.placed M (d,0,0) (span := g)
    ((D.start h).ge.trans ((D.separated h).strict.monotone (Nat.zero_le S.lo)))
    ((D.separated h).strict.monotone (S.nonempty.trans (Nat.le_succ S.hi)))
  have ha := D.policy_sound h α dir hc.1 hc.2 j hj
  have hej : D.anchor j = (policyAnchor P j).val := by
    cases j with
    | mk i b => cases b <;> rfl
  rw [hej] at ha
  exact ⟨ha.1,ha.2.1,hl.ge.trans ha.2.2.1,ha.2.2.2.trans (Nat.succ.inj hh).le⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
