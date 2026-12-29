/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRecords
public import IntervalSums.UniformSecond
public import IntervalSums.UniformRounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One joint LP for all objectives at full physical resolution

Only the proof of rounding selects a seed. Both estimates refer to
the same plan and its decoded word has the required letter marginals.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed Direct
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hn : 0 < n) (m M : ℕ)


variable [Fintype A] [Fintype S] [Fintype Z] [Nonempty I]
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (p : Mixed.Exponent)

local notation "D₀" => heights P V μ hμ false
local notation "emptyAt" => blankRaw P V m M
local notation "rowsAt" => uniformRecords P V hε hε' μ hμ hn m M a g
local notation "Y₀" => Direct.projection m M P V μ hμ false
local notation "argsAt" => Choice P V (Size.memory m)

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

set_option maxHeartbeats 1000000 in
theorem uniform_adaptive
    (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) (he : 96192 ≤ (2:ℝ)^m * ε) :
    Program.Adaptive P m M (ExpandedPositions.width 16 m) 16 V.H argsAt a g rowsAt Y₀ p μ ε := by
  intro s ht hp w
  have hw : Nonempty (AcceptedWord P) := by
    by_contra! h
    simp at ht
  let x₀ := hw.some.val
  let α := Mixed.alpha (fun z => (P.addr z).index) w
  have ha (i : I) : α i = ∑ z with (P.addr z).index = i, |w z| := by
    simp [α,Mixed.alpha,sum_filter]
  obtain ⟨hf,hd,hc,hk⟩ := uniform_positive P V hε hε' μ hμ hn m M a g s hp
  obtain ⟨seed,hl,hb,h₁⟩ := signed_coded_objective (r := p) m M P V μ hμ α w s ht
    (slack_positive m M P V μ hμ false s hd) hc (site_positive m M P V μ hμ false s hd)
    hk ha hn hu hm hμ' hs he
  let mode := EndpointMode.coded (Site.rule D₀ α seed)
  let q : ∀ v w z, probeAt P V hε hε' μ hμ mode hn α v w emptyAt z Unit :=
    fun _ _ _ => PatternRoles.Parallel.Probe.empty _ (fun _ _ => ())
  have hp' := fixed_positive P V hε hε' μ hμ hn m M α seed a g hf
  let u := ε / 2 * Mixed.dual (fun z => (P.addr z).index) μ p w
  refine ⟨_,codedPlan P V hε hε' μ hμ hn w α seed (le_refl _) emptyAt q x₀,hp',u,u,?_,?_,?_⟩
  · simp_rw [coded_joint P V hε hε' μ hμ hn w α seed (le_refl _) emptyAt q x₀]
    exact h₁
  · exact coded_second (p := p) P V hε hε' μ hμ hn w α seed (le_refl _) emptyAt q x₀
      a g s ht hp' ha hμ' hs hu hm he hl hb
  · exact le_of_eq (by unfold u; ring)

theorem uniform_joint {B : ℝ} (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) (he : 96192 ≤ (2:ℝ)^m * ε)
    (hb : (Nat.card (UniformColumns P V hε hε' μ hμ hn m M) : ℝ) ≤ B) :
    JointLP P μ p ε B := by
  letI : Finite (UniformColumns P V hε hε' μ hμ hn m M) := by
    unfold UniformColumns
    infer_instance
  let a := fun x : AcceptedWord P => fun z => (Scale.ranks P V x.val).r (P.addr z).cut
  let g := RankData.level P (Scale.levels P V)
  exact Program.adaptiveLP P m M (ExpandedPositions.width 16 m) 16 V.H argsAt a g
    (uniformRecords P V hε hε' μ hμ hn m M a g) Y₀ p hμ' hs hε.le
    (uniform_nonneg P V hε hε' μ hμ hn m M a g)
    (uniform_adaptive P V hε hε' μ hμ hn m M a g p hμ' hs hu hm he) hb

end
end IntervalSums.TurnRead.Physical
