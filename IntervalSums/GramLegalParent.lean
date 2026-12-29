/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalArmJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Parent edges and uniqueness of a cut owner

The parent edge is chosen in the enlarged derivation, before projecting
the grammar. The projected read counts the owners of each cut with
multiplicity, so even after enlargement two positive owners must agree.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Layout RankData Direct Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

private theorem parent_or_top {U T U' T' : Type} [DecidableEq T]
    {G : System U T} {H : System U' T'} (q : G.Projection H) {s : U}
    {x : Flow.Tree T} (hx : G.Valid s x) {t : T} (ht : 0 < x.count t) :
    x.top = t ∨ ∃ p, 0 < x.count p ∧ (∃ i : Port, G.port p i = G.port t .source) ∧
      (H.kids (q.tuple p)).Has (H.src (q.tuple t)) := by
  induction hx with
  | leaf p _ => exact .inl (Flow.Tree.count_leaf_pos.mp ht)
  | @unary p a e x h ih =>
    rcases Flow.Tree.count_unary_pos.mp ht with eq|hc
    · exact .inl eq
    right
    rcases ih hc with rfl|⟨u,hu,hs,hk⟩
    · refine ⟨p,Flow.Tree.count_top_pos _,⟨.left,?_⟩,?_⟩
      · simp [System.port,e,h.top]
      · rw [q.kids,q.src,e,h.top]; rfl
    exact ⟨u,Flow.Tree.count_unary_pos.mpr (.inr hu),hs,hk⟩
  | @split p a b e x y h h' ih ih' =>
    rcases Flow.Tree.count_split_pos.mp ht with eq|hc|hc
    · exact .inl eq
    · right
      rcases ih hc with rfl|⟨u,hu,hs,hk⟩
      · refine ⟨p,Flow.Tree.count_top_pos _,⟨.left,?_⟩,?_⟩
        · simp [System.port,e,h.top]
        · rw [q.kids,q.src,e,h.top]; exact .inl rfl
      exact ⟨u,Flow.Tree.count_split_pos.mpr (.inr (.inl hu)),hs,hk⟩
    right
    rcases ih' hc with rfl|⟨u,hu,hs,hk⟩
    · refine ⟨p,Flow.Tree.count_top_pos _,⟨.right,?_⟩,?_⟩
      · simp [System.port,e,h'.top]
      · rw [q.kids,q.src,e,h'.top]; exact .inr rfl
    exact ⟨u,Flow.Tree.count_split_pos.mpr (.inr (.inr hu)),hs,hk⟩

private theorem unique_count {T : Type} [DecidableEq T] {x : Flow.Tree T}
    (f : T → Prop) [DecidablePred f]
    (he : (∑ j : x.Node, if f (x.tupleAt j) then (1:ℝ) else 0) = 1)
    {p q : T} (hp : 0 < x.count p) (hq : 0 < x.count q) (ha : f p) (hb : f q) : p = q := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
  norm_cast at he
  obtain ⟨j,hj⟩ := card_eq_one.mp he
  have eq (t : T) (ht : 0 < x.count t) (hf : f t) : t = x.tupleAt j := by
    rw [← x.count_nodes] at ht
    obtain ⟨i,hi⟩ := nonempty_of_sum_ne_zero ht.ne'
    have h := (mem_filter.mp hi).2
    have hm : i ∈ univ.filter (fun i => f (x.tupleAt i)) :=
      mem_filter.mpr ⟨mem_univ _,h.symm ▸ hf⟩
    rw [hj,mem_singleton] at hm
    exact h.symm.trans (congrArg x.tupleAt hm)
  exact (eq p hp ha).trans (eq q hq hb).symm

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values
attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "plan" => e.withKeys.plan
local notation "v₀" => (plan).proj.tuple

theorem parent_exists {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x)
    {t : (plan).T} (ht : 0 < x.count t) (hl : (src (v₀ t)).2 ≠ none)
    (hh : level P V (v₀ t) < V.H+1) :
    ∃ p : (plan).T, 0 < x.count p ∧
      (∃ i : Port, (plan).system.port p i = (plan).system.port t .source) ∧
      (kids (v₀ p)).Has (src (v₀ t)) ∧
      Tally.owns (v₀ p) (level P V (v₀ t)+1) (src (v₀ t)).1.lo := by
  have hx' := (plan).proj.accepted hx
  rcases parent_or_top (plan).proj hx.2 ht with rfl|⟨p,hp,hi,hk⟩
  · have htop : level P V ((x.map v₀).top) = V.H+1 := hx'.1.1.1
    rw [Flow.Tree.map_top] at htop
    exact (hh.ne htop).elim
  have hpos := Flow.Tree.positive_map (v₀) hp
  obtain ⟨hs,he,hlo,hhi⟩ := (Schedule.occupied (carries k) hx'.2 hpos hk).1 hl
  have hspan := (occurs_of_valid hx'.2 hpos).child_span hk
  exact ⟨p,hp,hi,hk,hs,he,hlo,hspan.trans hhi⟩

theorem owner_unique {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x)
    {p q : (plan).T} (hp : 0 < x.count p) (hq : 0 < x.count q)
    {h : ℕ} {c : Fin (n+1)} (ha : Tally.owns (v₀ p) h c) (hb : Tally.owns (v₀ q) h c) :
    p = q := by
  refine unique_count (fun t => Tally.owns (v₀ t) h c) ?_ hp hq ha hb
  have hh : h ≤ V.H+1 := by
    rw [← ha.2.1]
    exact Nat.le_of_lt_succ (src (v₀ p)).1.level.isLt
  let g : Fin (2^k) → ℝ := fun _ => 1
  have he := read id c g (carries k) le_rfl hh ((plan).proj.accepted hx)
  rw [Flow.Tree.map_total,← Flow.Tree.sum_nodes] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  unfold Tally.owns observe localRead
  cases (src (v₀ (x.tupleAt j))).2 <;> simp [g,level,eq_comm]

end
end IntervalSums.TurnRead.Physical.Build.Closed.PacketExperiment
