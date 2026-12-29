/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactMixed
public import IntervalSums.PacketIncidenceMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact sampled-target error on the packet law

For the unconditioned average, extend the ranks arbitrarily to
nonaccepted inputs. Only positive-weight packet trees enter the
proof, and on them these ranks are the canonical projected ones.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

def packetRanks (T : Flow.Tree fullTuple) : RankData n V.H :=
  if h : (TurnRead.base P V k).Accepted (T.map Prod.fst) then
    Scale.decoded (Decorated.decode h).choose_spec.2.1
  else ⟨fun _ => 0,fun _ _ _ => le_rfl,fun _ => Nat.two_pow_pos _⟩

def exactScore (w : Z → ℝ) (T : Flow.Tree fullTuple) :=
  T.total (fun t => ∑ z, if t.2.2.2.2.targets z then
    w z * t.2.2.2.2.exactPayoff (packetRanks T) z else 0)

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)

theorem packetRanks_eq : packetRanks T = H.ranks := by
  rw [packetRanks,dif_pos H.projected]
  rfl

theorem exactScore_eq (w : Z → ℝ) : exactScore w T = H.exactSum w := by
  rw [exactScore,H.packetRanks_eq]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "views" => listRun_view P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "realAt" => listRun_realize P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk
local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp


theorem packet_rank_shifts :
    Certification.Shifts ((F₀).law.map packetRanks) m := by
  intro h hh t b j hj
  have he := packet_anchor P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp t ((Nat.le_add_left _ _).trans hk) (Nat.le_succ_of_le hh) b j hj
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun i _ => ?_
  change (F₀).law.Ω at i
  rcases ((F₀).law.nonneg i).eq_or_lt with hz|hi
  · simp [Law.map,← hz]
  have hw := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp i hi
  dsimp only [Law.map]
  exact congrArg (fun r => if Shift.Records V.H h (Full.cap m) r b (j+1)
    then (F₀).law.weight i else 0)
    ((congrArg (fun d => d.r t) hw.packetRanks_eq).trans (hw.ranks_eq t))

local notation "projection" => Ports.erase (TurnRead.base P V k) (envAt) (saved)

variable [Nonempty I] {p : Mixed.Exponent}

theorem packet_exact_abs (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) :
    (F₀).law.avg (fun T => |(∑ z, weight z * P.value (Program.word projection x₀ T) z) -
      exactScore weight T|) ≤
      (3 * ε / 8 + 6180 / (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  let d := heights P V μ hμ weighted
  let L := (F₀).law.map packetRanks
  have hsh : Certification.Shifts L m :=
    packet_rank_shifts P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score a g s ht hp
  have he := Certification.expenses_avg d L P hε hn rfl hμ' hs (F₀).normal hsh hM (p := p)
    (hcase.imp (fun h => ⟨congrArg EndpointMode.ordinary h.1,h.2⟩)
      (fun h => ⟨congrArg EndpointMode.ordinary h.1,h.2⟩)) weight
  rw [show L = (F₀).law.map packetRanks from rfl,Law.map_avg] at he
  refine le_trans ?_ he
  refine (F₀).law.avg_mono fun i hi => ?_
  have hw := packet_derivation P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp i hi
  rw [← hw.decodedWord_eq x₀,hw.exactScore_eq,hw.packetRanks_eq]
  exact hw.exact_error weight

theorem packet_exact_bound (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) :
    |(F₀).law.avg (fun T => ∑ z, weight z * P.value (Program.word projection x₀ T) z) -
      (F₀).law.avg (exactScore weight)| ≤
      (3 * ε / 8 + 6180 / (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) μ p weight := by
  rw [← Law.avg_sub]
  exact ((F₀).law.abs_avg_le _).trans
    (packet_exact_abs P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
      a g s ht hp hμ' hs hM hcase)

end
end IntervalSums.TurnRead.Physical
