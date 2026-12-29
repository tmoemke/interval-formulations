/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSiteTotals
public import IntervalSums.PacketPairPick
public import IntervalSums.PacketVerifierPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reindexing arbitrary pair charges by realized sites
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
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}


open RankData Direct Comparison.Pivot.Band.MarkRoute

namespace Direct.Site

variable {L : ℕ} (R : RankData n L) (seed : PhysicalSeeds m M) (G : Site n L m)

def asPair : PairSample m M :=
  ⟨R.block G.h.val (G.src R),R.block G.h.val (G.dst R),seed⟩

theorem asPair_eq {h : Fin (L+1)} {dir : Option Bool} {d : Fin (Full.cap m)}
    {x : ℕ} (hx : x ∈ R.occupied h.val) (hp : Cuts.present R h.val x dir) :
    (make R h x dir d).asPair R seed =
      ⟨R.block h.val x,R.block h.val (Cuts.dest x dir),seed⟩ := by
  have hy : Cuts.dest x dir ∈ R.occupied h.val := by
    cases dir
    · exact hx
    · rename_i a
      obtain ⟨y,hy,hne⟩ := hp
      rw [Cuts.dest_eq hne]
      exact hy
  have hu : R.index h.val (ends R h.val x).1 = x :=
    (R.mem_block hx _).mp ⟨le_rfl,(R.block _ _).nonempty⟩
  have hv : R.index h.val (ends R h.val (Cuts.dest x dir)).1 = Cuts.dest x dir :=
    (R.mem_block hy _).mp ⟨le_rfl,(R.block _ _).nonempty⟩
  simp only [asPair,src,dst,make,hu,hv]

end Direct.Site

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (ht : 0 < T.count t) (h : Fin (V.H+1)) (dir : Option Bool) (d : Fin (Full.cap m))

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "owner" => src (Packet.tuple (pkg))

def assigned (G : Site n V.H m) :=
  G.h = h ∧ G.dir = dir ∧ G.d = d ∧ G.Realized H.ranks ∧ (pkg).covers G.h G.lo

local notation "topSeed" => Packet.seed (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Flow.Tree.top T)))))

include ht
private theorem siteAssigned (hm : 0 < m) (G : Site n V.H m) (hg : H.assigned t h dir d G) :
    d.val / 2 < m ∧ sampledPair h.val dir d T t = some (G.asPair H.ranks topSeed) ∧
    G = Site.make H.ranks h (H.blockIndex t) dir d := by
  obtain ⟨hh,hdir,hd,hr,hc⟩ := hg
  have ha := (H.atBlock_iff t ht dir hc.1 G).mpr ⟨hr,hdir,hc⟩
  have hp : h.val = (pkg).height := hh ▸ hc.2.1
  let k := sourceDistance P V m (pkg).tuple (pkg).height dir
  have hk : k = Site.range V.H m (pkg).height (H.blockIndex t) dir := by
    cases dir
    · rfl
    · exact H.forecast_lookup t ht hc.1 _
  obtain ⟨hret,hpr,hl,he⟩ :=
    Site.atBlock_spec H.ranks G _ _ _ k hk ha
  have hd' : d = k := hd.symm.trans (congrArg Site.d he)
  have hg' : G = Site.make H.ranks h (H.blockIndex t) dir d := by
    rw [hd']
    have hv : h = ⟨(pkg).height,Nat.lt_succ_of_le hl⟩ := Fin.ext hp
    rw [hv]
    exact he
  refine ⟨?_,?_,hg'⟩
  · rw [hd']
    rcases hret with h | h
    · simp [k,h,sourceDistance,PatternRoles.singleton,hm]
    · exact h.2
  rw [hg',Site.asPair_eq _ _ (show H.blockIndex t ∈ H.ranks.occupied h.val by
      rw [hp]; exact H.ranks.index_mem _ _) (by rw [hp]; exact hpr),
    sampledPair,dif_pos H.projected,hp,hd']
  change selectPair _ _ _ H.ranks (pkg) = _
  rw [selectPair,if_pos ⟨⟨rfl,Option.isSome_iff_ne_none.mpr hc.1⟩,rfl,
    hret.imp_right And.left,hpr⟩,H.uniform_seed t ht]
  rfl

private theorem pairAssigned (hd : d.val / 2 < m)
    (hs : sampledPair h.val dir d T t ≠ none) :
    ∃ G, H.assigned t h dir d G := by
  rw [sampledPair,dif_pos H.projected] at hs
  change selectPair _ _ _ H.ranks (pkg) ≠ none at hs
  rw [selectPair] at hs
  dsimp only at hs
  split at hs
  · rename_i hyes
    obtain ⟨hl,hd',hp,hpr⟩ := hyes
    have hh : (pkg).height = h.val := hl.1
    have hl := Option.isSome_iff_ne_none.mp hl.2
    rw [← hh] at hd' hpr
    have hk : d = Site.range V.H m (pkg).height (H.blockIndex t) dir := by
      rw [← hd']
      cases dir
      · rfl
      · exact H.forecast_lookup t ht hl _
    change Cuts.present H.ranks (pkg).height (H.blockIndex t) dir at hpr
    let G := Site.make H.ranks h (H.blockIndex t) dir d
    have hg : G.atBlock H.ranks (pkg).height (H.blockIndex t) dir := by
      rw [hh]
      rw [hh] at hk hpr
      exact Site.make_atBlock _ _ _ _ _ (Nat.le_of_lt_succ h.isLt)
        (by rw [← hh]; exact H.ranks.index_mem _ _) hk (hp.imp_right fun h => ⟨h,hd⟩) hpr
    have ha := (H.atBlock_iff t ht dir hl G).mp hg
    exact ⟨G,rfl,rfl,rfl,ha.1,ha.2.2⟩
  contradiction

private theorem pair_node (hm : 0 < m)
    (f : ℕ → Option Bool → Fin (Full.cap m) → PairSample m M → ℝ) :
    (if d.val / 2 < m then (sampledPair h.val dir d T t).elim 0 (f h.val dir d) else 0) =
      ∑ G : Site n V.H m, if H.assigned t h dir d G then
        f G.h.val G.dir G.d (G.asPair H.ranks topSeed) else 0 := by
  by_cases he : ∃ G, H.assigned t h dir d G
  · obtain ⟨G,hg⟩ := he
    obtain ⟨hd,hp,hg'⟩ := H.siteAssigned t ht h dir d hm G hg
    rw [sum_eq_single_of_mem G (mem_univ _)]
    · rw [if_pos hg,if_pos hd,hp,Option.elim_some,hg.1,hg.2.1,hg.2.2.1]
    intro G' _ hne
    exact if_neg fun hg'' => hne ((H.siteAssigned t ht h dir d hm G' hg'').2.2.trans hg'.symm)
  rw [sum_eq_zero (fun G _ => if_neg fun hg => he ⟨G,hg⟩)]
  split
  · rename_i hd
    rw [not_not.mp (mt (H.pairAssigned t ht h dir d hd) he)]
    rfl
  rfl

omit ht in
private theorem pair_group (hm : 0 < m)
    (f : ℕ → Option Bool → Fin (Full.cap m) → PairSample m M → ℝ) :
    (if d.val / 2 < m then
        T.total (fun t => (sampledPair h.val dir d T t).elim 0 (f h.val dir d)) else 0) =
      ∑ G : Site n V.H m, if G.h = h ∧ G.dir = dir ∧ G.d = d ∧ G.Realized H.ranks then
        f G.h.val G.dir G.d (G.asPair H.ranks topSeed) else 0 := by
  rw [← T.sum_nodes,ite_sum_zero]
  simp_rw [fun j => H.pair_node (T.tupleAt j) (node_count (T := T) j) h dir d hm f]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  by_cases hg : G.h = h ∧ G.dir = dir ∧ G.d = d ∧ G.Realized H.ranks
  · have hh := congrArg (· * f G.h.val G.dir G.d (G.asPair H.ranks topSeed)) (H.covers_count G.h G.lo)
    rw [if_pos hg]
    simpa only [assigned,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,true_and,
      sum_mul,ite_mul,one_mul,zero_mul] using hh
  rw [if_neg hg]
  exact sum_eq_zero fun j _ => if_neg fun hp => hg ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
omit ht in
theorem site_pairs (hm : 0 < m)
    (f : ℕ → Option Bool → Fin (Full.cap m) → PairSample m M → ℝ) :
    (∑ G : Site n V.H m, if G.Realized H.ranks then f G.h.val G.dir G.d
      ⟨H.ranks.block G.h.val (G.src H.ranks), H.ranks.block G.h.val (G.dst H.ranks),
        T.top.2.2.2.2.seed⟩ else 0) =
      ∑ h : Fin (V.H+1), ∑ dir, ∑ d : Fin (Full.cap m), if d.val / 2 < m then
        T.total (fun t => (sampledPair h.val dir d T t).elim 0 (f h.val dir d)) else 0 := by
  simp_rw [fun h dir d => H.pair_group h dir d hm f]
  simp_rw [sum_comm (s := (univ : Finset (Fin (Full.cap m))))
    (t := (univ : Finset (Site n V.H m))),
    sum_comm (s := (univ : Finset (Option Bool))) (t := (univ : Finset (Site n V.H m))),
    sum_comm (s := (univ : Finset (Fin (V.H+1)))) (t := (univ : Finset (Site n V.H m)))]
  refine sum_congr rfl fun G _ => ?_
  simp [ite_and,Site.asPair]

end VerifierTree
end
end IntervalSums.TurnRead.Physical
