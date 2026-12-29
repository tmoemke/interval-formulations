/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarksRoute
public import IntervalSums.GramOrdinaryMarkTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Additive mark observations from local verifier labels

Each verifying occurrence needs the endpoint cells, the leaf name and
the common seed. Its tuple supplies the physical cut. The proof sums
over all sites, using uniqueness of the site for an occupied block and
uniqueness of the verifier for its threshold.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions RankData Direct Enlarged
  Comparison.Pivot.Band Anchor.Subdivision.Witness Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] states labels eqU eqT

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    (L : PacketPlan (k := k) P V μ hμ mode hn m M)
    (seed : Flow.Tree L.T → PhysicalSeeds m M)

local notation "D₀" => heights P V μ hμ mode
local notation "R₀" => projectedRanks L.proj
local notation "v₀" => L.proj.tuple

abbrev VerifierName (M : ℕ) (d : Fin (Full.cap m)) :=
  Option (Anchor.Cell × Anchor.Cell) × Origin.MarkName M d × PhysicalSeeds m M

def HasVerifierNames : Prop :=
  ∀ (t : MarkPool.Group V.H m) (i : Fin (perfect (m-t.2.2.val/2)).size),
    ∃ read : L.T → Option (VerifierName M t.2.2),
      ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
        ∀ v, 0 < x.count v →
        verifies id t.1.val (rankTest (m-t.2.2.val/2) t.1.val i) (v₀ v) → ∀ u,
          read v = some u ↔ ∃ G : Site n V.H m, MarkPool.group G = t ∧ G.Realized (R₀ x) ∧
            (R₀ x).index t.1.val (src (v₀ v)).1.lo = G.src (R₀ x) ∧
            let a := (G.pair M R₀ x (seed x)).mark D₀ t.1.val t.2.2 i
            u = (a.1,a.2.1,seed x)

omit [Fintype I] in
private theorem site_unique {H : ℕ} (R : RankData n H) (t : MarkPool.Group H m) (a : ℕ)
    (G : Site n H m) (hg : MarkPool.group G = t) (hr : G.Realized R) (he : a = G.src R) :
    G = Site.make R t.1 a t.2.1 (Site.range H m t.1.val a t.2.1) := by
  subst t
  exact (Site.atBlock_spec R G _ _ _ _ rfl ⟨hr,rfl,rfl,he.symm⟩).2.2.choose_spec

theorem additive_of_names (hk : m ≤ k) (hnames : L.HasVerifierNames seed) :
    L.AdditiveMarks seed := by
  intro t i F
  obtain ⟨read,he⟩ := hnames t i
  let z := rankTest (m-t.2.2.val/2) t.1.val i
  let fee (v : L.T) := if verifies id t.1.val z (v₀ v) then
    (read v).elim 0 (fun u => F (u.1,u.2.1,cut id t.1.val z (v₀ v)) u.2.2) else 0
  refine ⟨fee,?_⟩
  intro x hx hp
  let R := R₀ x
  have ha := L.proj.accepted hx
  have hr (c) : R.r c = rank (x.map L.proj.tuple) c := by
    unfold R
    rw [projectedRanks,dif_pos ha]
    rfl
  let value (G : Site n V.H m) := (G.pair M R₀ x (seed x)).mark D₀ t.1.val t.2.2 i
  let weight (G : Site n V.H m) :=
    if MarkPool.group G = t ∧ G.Realized R then F (value G) (seed x) else 0
  let vote (v : L.T) (G : Site n V.H m) :=
    if verifies id t.1.val z (v₀ v) ∧ R.index t.1.val (src (v₀ v)).1.lo =
      R.index t.1.val G.lo then (1:ℝ) else 0
  have one (G : Site n V.H m) : x.total (fun v => vote v G) = 1 := by
    have hc := Closed.MarkRoute.verifier_count ha hr t.1 G.lo z
    rw [Flow.Tree.map_total] at hc
    exact hc
  have point (v : L.T) (hv : 0 < x.count v) :
      fee v = ∑ G : Site n V.H m, vote v G * weight G := by
    by_cases hy : verifies id t.1.val z (v₀ v)
    · rw [show fee v = _ from if_pos hy]
      let a := R.index t.1.val (src (v₀ v)).1.lo
      have zero (G : Site n V.H m) (hg : ¬ (MarkPool.group G = t ∧ G.Realized R ∧ a = G.src R)) :
          vote v G * weight G = 0 := by
        by_cases hw : MarkPool.group G = t ∧ G.Realized R
        · have hh : G.h = t.1 := congrArg Prod.fst hw.1
          have hne : a ≠ R.index t.1.val G.lo := by
            rw [← hh]
            exact fun e => hg ⟨hw.1,hw.2,e⟩
          have hzero : vote v G = 0 := if_neg (fun h => hne h.2)
          rw [hzero,zero_mul]
        simp only [weight,if_neg hw,mul_zero]
      by_cases existsSite : ∃ G : Site n V.H m, MarkPool.group G = t ∧ G.Realized R ∧ a = G.src R
      · obtain ⟨G,hg,hg',heq⟩ := existsSite
        have hread := (he x hx hp v hv hy ((value G).1,(value G).2.1,seed x)).mpr
          ⟨G,hg,hg',heq,rfl⟩
        have hh : G.h = t.1 := congrArg Prod.fst hg
        have hi : a = R.index t.1.val G.lo := by rw [← hh]; exact heq
        have hm := site_mark (canonical_site ha hr (Flow.Tree.positive_map L.proj.tuple hv) hy)
          ((Nat.sub_le _ _).trans hk)
        have hcut : cut id t.1.val z (v₀ v) = (value G).2.2 := by
          change _ = (R.block G.h.val (G.src R)).mark _ _
          rw [hh,← heq]
          exact hm
        rw [sum_eq_single G,hread,Option.elim_some,hcut]
        · have hvote : vote v G = 1 := if_pos ⟨hy,hi⟩
          have hw : weight G = F (value G) (seed x) := if_pos ⟨hg,hg'⟩
          rw [hvote,hw,one_mul]
        · intro J _ hne
          apply zero J
          rintro ⟨hj,hj',hj''⟩
          exact hne ((site_unique R t a J hj hj' hj'').trans (site_unique R t a G hg hg' heq).symm)
        simp
      have hnone : read v = none := by
        cases hh : read v with
        | none => rfl
        | some u =>
          obtain ⟨G,hg,hg',heq,_⟩ := (he x hx hp v hv hy u).mp hh
          exact (existsSite ⟨G,hg,hg',heq⟩).elim
      rw [hnone,Option.elim_none]
      exact (sum_eq_zero fun G _ => zero G (fun h => existsSite ⟨G,h⟩)).symm
    simp [fee,vote,hy]
  rw [← x.sum_nodes]
  simp_rw [fun j => point (x.tupleAt j) (Flow.Tree.count_top_of_mem_subtrees (List.get_mem x.subtrees j))]
  rw [sum_comm]
  change _ = ∑ G, weight G
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_mul]
  have hc := one G
  rw [← x.sum_nodes] at hc
  rw [hc,one_mul]

end
end IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan
