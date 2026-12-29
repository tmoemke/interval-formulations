/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildExperiment
public import IntervalSums.GramGeoPacketTrueTest
public import IntervalSums.GramGeoPacketTrueTotals
public import IntervalSums.GramGeoPacketTruthfulRank
public import IntervalSums.GramGeoPacketRankValue
public import IntervalSums.GramGeoPacketTruthful

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The exact objective identity on truthful input trees
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false


section Root
open Signed Finset
private theorem projected_root {S T U V : Type} {H : System S T} {G : System U V}
    (p : Projection H G) (hg : G.RootsSeparate) (f : T → ℝ)
    {s : S} {x : Flow.Tree T} (hx : H.Valid s x) :
    x.total (fun t => if G.root (G.src (p.tuple t)) then f t else 0) =
      if G.root (p.state s) then f x.top else 0 := by
  induction hx with
  | leaf => simp only [Flow.Tree.total,Flow.Tree.top,p.src]
  | @unary t q h _ _ ih =>
    have hn : ¬ G.root (p.state q) := fun hr => hg (p.tuple t) _ hr (by rw [p.kids,h]; rfl)
    rw [Flow.Tree.total,ih,if_neg hn,add_zero,p.src]
    rfl
  | @split t q r h _ _ _ _ ih ih' =>
    have hn : ¬ G.root (p.state q) :=
      fun hr => hg (p.tuple t) _ hr (by rw [p.kids,h]; exact Or.inl rfl)
    have hn' : ¬ G.root (p.state r) :=
      fun hr => hg (p.tuple t) _ hr (by rw [p.kids,h]; exact Or.inr rfl)
    rw [Flow.Tree.total,ih,ih',if_neg hn,if_neg hn',add_zero,add_zero,p.src]
    rfl

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Choice P V k)] [DecidableEq (Choice P V k)] [Fintype (Legal (base P V k))]
    {r e : ℕ} {U T J : Type} [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {G : System U T} {L : Layout n m M r e (Legal (base P V k)) J}
    {π : Projection G (base P V k)}
    {D : Choice P V k → L.Choices T}
    (a : Layout.Assignment π (fun ω : Legal (base P V k) => ω.val) D (PhysicalSeeds m M))

local notation "Tuple" => Choice P V k
local notation "uniform" => Law.uniform (PhysicalSeeds m M)
local notation "G₀" => base P V k
local notation "proj" => π.tuple

private theorem input_seed (label : T → PhysicalSeeds m M)
    (hu : a.seed = uniform)
    (hl : ∀ ω v hv b, (a.localDraw ω v hv b).all.law.Supports (fun t => label t = b)) :
    ∀ (ω : Legal (base P V k)) (f : PhysicalSeeds m M → ℝ),
      (a.edges.feasible ω).law.avg (fun x => f (label x.top)) = (uniform).avg f := by
  intro ω f
  let root (v : Tuple) := (G₀).root ((G₀).src v)
  let score (t : T) := if root (proj t) then f (label t) else 0
  let g (v : Tuple) := if root v then (uniform).avg f else 0
  have he (v : Tuple) : (D v).test ω score = ω.val.count v * g v := by
    refine (a.local_test ω v score (fun b => if root v then f b else 0) ?_).trans ?_
    · intro hv b
      let d := a.localDraw ω v hv b
      refine Eq.trans ?_ (d.all.law.avg_const d.all.unit _)
      refine d.all.law.avg_congr fun j hj => ?_
      dsimp only [score]
      rw [d.projects j hj,hl ω v hv b j hj]
    rw [hu]
    by_cases h : root v
    · simp only [g,if_pos h]
    simp only [g,if_neg h,Law.avg_const _ (Law.uniform_normal _)]
  let A := a.edges.feasible ω
  rw [A.law.avg_congr (g := Flow.Tree.total score) ?_,a.edges.occurrence]
  · simp_rw [he]
    rw [Flow.Tree.reconstruct]
    exact (ω.property.2.sum_root_test (TurnRead.separated _) (fun _ => (uniform).avg f)).trans
      (if_pos ω.property.1)
  intro j hj
  have hx := A.supports j hj
  exact ((projected_root π (TurnRead.separated _) (fun t => f (label t)) hx.2).trans
    (if_pos (π.root _ hx.1))).symm

end Root

section General
variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype W]

local notation "planAt" => packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

private theorem count_transfer {U : Type} {a b : DecidableEq U} {T : Flow.Tree U} {t : U}
    (h : 0 < @Flow.Tree.count U a T t) : 0 < @Flow.Tree.count U b T t := by
  cases Subsingleton.elim a b
  exact h

theorem score_of_sampled (value : RankData n V.H → PhysicalSeeds m M → Z → ℝ)
    (hv : ∀ {T : Flow.Tree fullTuple} (H : VerifierTree weight hk probe T),
      sampledValue weight T = ∑ z, weight z * value H.ranks T.top.2.2.2.2.seed z)
    (ω : Legal (TurnRead.base P V k)) :
    ((planAt).edges.feasible ω).law.avg (Tree.total (packetScore weight)) =
      (Law.uniform (PhysicalSeeds m M)).avg (fun b =>
        ∑ z, weight z * value (legalRanks P V ω) b z) := by
  let L := ((planAt).edges.feasible ω).law
  let f := fun T : Flow.Tree fullTuple => T.total (fixedScore weight)
  have he : L.avg (Tree.total (packetScore weight)) =
      L.avg f + L.avg (Tree.total (exitScore weight)) := by
    rw [← Law.avg_add]
    exact Law.avg_congr _ fun _ _ => Tree.total_add _ _ _
  have hExit : L.avg (Tree.total (exitScore weight)) = L.avg (Tree.total (trueExit ω weight)) :=
    true_exit_avg (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω
  have hseed := input_seed (planAt) (fun t => t.2.1.1.1) rfl (fun _ _ _ _ _ _ => rfl) ω
  rw [he,hExit,← Law.avg_add,← hseed]
  refine Law.avg_congr _ fun i hi => ?_
  have H := truthful_verifier (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω i hi
  have hw := truthful_witness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω i hi
  rw [H.true_total ω (fun t h => hw t (count_transfer h))]
  refine H.value_eq.trans ((hv H).trans ?_)
  rw [H.truthful_ranks ω (fun t h => hw t (count_transfer h)),H.seed_source]

end General

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] [NeZero (Scale.digits ε)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype W]

local notation "planAt" => packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

theorem true_score_avg (ω : Legal (TurnRead.base P V k)) :
    (((planAt).edges.feasible ω).law).avg (Tree.total (packetScore weight)) =
      (Law.uniform (PhysicalSeeds m M)).avg (fun b =>
        ∑ z, weight z * rankValue P V μ hμ weighted α (legalRanks P V ω) b z) :=
  score_of_sampled (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    (rankValue P V μ hμ weighted α) (fun H => H.sampled_rank_value) ω

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
