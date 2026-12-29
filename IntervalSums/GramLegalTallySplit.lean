/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalTallyLink

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Certifying neighbors on the meeting tuple

A retained turn record fixes one of the two central descendants of the
meeting block. Its neighbor is occupied exactly when the two truncated gap
tests of the ordinary split pass. Thus an arm can be checked using only
tuples at the split and its two extreme descendants.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
  Direct Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

namespace Tally

private theorem residue {H m h x : ℕ} {a : Bool} (d : Fin (Full.cap m))
    (hr : Shift.Records H h (Full.cap m) (x * 2^h) (!a) d.val) :
    let b := (2*(x/2^d.val)+1)*2^(d.val-1)
    if a then x = b else x + 1 = b := by
  obtain ⟨hd,_,_,hp,hs⟩ := hr
  replace hs := hs.resolve_left d.isLt.ne
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos h)] at hp hs
  have he : x % 2^d.val = x % 2^(d.val-1) + 2^(d.val-1) * (x / 2^(d.val-1) % 2) := by
    conv => lhs; rw [show (2:ℕ)^d.val = 2^(d.val-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hd]]
    rw [Nat.mod_mul]
  have hq : (2*(x/2^d.val)+1)*2^(d.val-1) = x / 2^d.val * 2^d.val + 2^(d.val-1) := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm 2,Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel hd]
  have hc := Nat.mod_add_div x (2^d.val)
  rw [Nat.mul_comm] at hc
  have ht := Nat.two_pow_pos (d.val-1)
  have hu := Nat.mod_lt (x / 2^(d.val-1)) (by decide : 0 < 2)
  have hm : 2^d.val = 2^(d.val-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rcases (show x / 2^(d.val-1) % 2 = 0 ∨ x / 2^(d.val-1) % 2 = 1 by omega) with hz|hz <;>
    rw [hz] at he <;> cases a <;> simp [Shift.mask] at hp hs he ⊢ <;> omega

theorem present_iff_cross {n H m h x : ℕ} (R : RankData n H) (hx : x ∈ R.occupied h)
    {a : Bool} (d : Fin (Full.cap m)) (hr : Shift.Records H h (Full.cap m) (x * 2^h) (!a) d.val) :
    Cuts.present R h x (some a) ↔ R.Cross h (d.val-1) (x / 2^d.val) := by
  have he := residue d hr
  let b := (2*(x/2^d.val)+1)*2^(d.val-1)
  have hb : 0 < b := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  change _ ↔ b - 1 ∈ R.occupied h ∧ b ∈ R.occupied h
  cases a
  · change x + 1 = b at he
    rw [← he,Nat.add_sub_cancel]
    simp [Cuts.present,hx]
  change x = b at he
  rw [← he,and_iff_left hx]
  constructor
  · rintro ⟨y,hy,hy'⟩
    change y+1 = x at hy'
    rw [← hy',Nat.add_sub_cancel]
    exact hy
  intro hy
  exact ⟨x - 1,hy,Nat.sub_add_cancel (by omega)⟩

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)]

def owns (v : Choice P V k) (h : ℕ) (c : Fin (n+1)) : Prop :=
  (src v).2 ≠ none ∧ level P V v = h ∧ (src v).1.lo ≤ c ∧ c ≤ (src v).1.hi

theorem owns_iff (R : RankData n V.H) {v : Choice P V k} {ω : Legal (base P V k)}
    (hv : labelled P V v ω) (hr : ∀ t, R.r t = TurnRead.rank ω.val t)
    {h : ℕ} (hh : level P V v = h) (c : Fin (n+1)) :
    owns v h c ↔ R.index h c = R.index h (src v).1.lo := by
  obtain ⟨hl,hu⟩ := block_bounds R v hv hr
  rw [← hh,← R.mem_block (R.index_mem _ _),hl,Nat.succ.inj hu]
  simp [owns,hv.2]

end Tally

namespace PacketPlan

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode}
    {hn : 0 < n} (L : PacketPlan (k := k) P V μ hμ mode hn m M)

local notation "v₀" => L.proj.tuple

theorem owner {x : Flow.Tree L.T} (hx : L.system.Accepted x)
    {u : ℕ} (hu : u ≤ V.H+1) (c : Fin (n+1)) :
    ∃ t, 0 < x.count t ∧ Tally.owns (v₀ t) u c := by
  let g : Fin (2^k) → ℝ := fun _ => 1
  have he := read id c g (carries k) le_rfl hu (L.proj.accepted hx)
  rw [Flow.Tree.map_total,← Flow.Tree.sum_nodes] at he
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne (one_ne_zero : (1:ℝ) ≠ 0))
  refine ⟨x.tupleAt j,Flow.Tree.count_top_of_mem_subtrees (List.get_mem x.subtrees j),?_⟩
  unfold Tally.owns
  unfold observe localRead at hj
  cases hs : (src (v₀ (x.tupleAt j))).2 <;> rw [hs] at hj <;> simp [g,level] at hj ⊢
  exact hj

variable [Fintype (Choice P V k)]

local notation "atSlot" => fun t => legalPlacement (k := k) P V μ hμ mode hn m (v₀ t)
local notation "dist" => fun t a => sourceDistance P V m (v₀ t) (level P V (v₀ t)) (some a)

theorem reads_of_splits (hk : Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    (w : L.T → Key n m M)
    (hkey : ∀ t ω, 0 < Layout.Choices.mass L.draws ω t → (src (v₀ t)).2 ≠ none →
      Tally.LocalKey μ hμ mode hn (v₀ t) (w t))
    (live : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      ∀ t : L.T, 0 < x.count t → (src (v₀ t)).2 ≠ none → ∀ a : Bool,
      let u := level P V (v₀ t)
      let d := (dist) t a
      Site.retained (some a) d →
      ∀ p : L.T, 0 < x.count p → Tally.owns (v₀ p) (u+d.val) (src (v₀ t)).1.lo →
      (Placement.enabled (w t).1 (Cuts.switchDownSlot d a) ↔
        Ordinary.crosses (Decorated.base (v₀ p)) u) ∧
      (Ordinary.crosses (Decorated.base (v₀ p)) u →
        ∀ j, 0 < x.count j → (src (v₀ j)).2 ≠ none → level P V (v₀ j) = u →
          Tally.owns (v₀ p) (u+d.val) (src (v₀ j)).1.lo → (dist) j (!a) = d →
          Placement.enabled (w j).1 (Cuts.receiving d a) ∧
          Cuts.pathScales ((atSlot) t) (w t) (Cuts.switchDownSlot d a) =
            Cuts.pathScales ((atSlot) j) (w j) (Cuts.receiving d a))) :
    L.ReadsWidths w := by
  apply L.reads_of_links w hkey
  intro x hx hpos t ht hl a u R i d hret
  let ω : Legal (base P V k) := ⟨_,L.proj.accepted hx⟩
  have hr (c) : R.r c = TurnRead.rank ω.val c := by
    unfold R
    rw [projectedRanks,dif_pos (L.proj.accepted hx)]
    rfl
  have ha (b) (hb : 0 < x.count b) (hs : (src (v₀ b)).2 ≠ none) :
      labelled P V (v₀ b) ω := ⟨Flow.Tree.positive_map _ hb,hs⟩
  have hd : d = PatternRoles.lookup V.H m u (Turns.memory _ i) (!a) :=
    Tally.distance R _ (ha t ht hl) hr hk (some a)
  have hc : Shift.Records V.H u (Full.cap m) (i * 2^u) (!a) d.val := by
    have hu : 0 < d.val := (hret.resolve_left (by simp)).1
    rw [hd] at hu ⊢
    exact lookup_positive_record hu
  obtain ⟨p,hp,hown⟩ := L.owner hx hc.2.2.1 (src (v₀ t)).1.lo
  let H := Tally.owns_iff R (ha p hp hown.1) hr hown.2.1
  have hi : i / 2^d.val = R.index (u + d.val) (src (v₀ p)).1.lo := by
    rw [← (H _).mp hown,R.index_add]
  have hlev : (src (v₀ p)).1.level.val = u + (d.val - 1) + 1 := by
    rw [Nat.add_assoc,Nat.sub_add_cancel hc.1]
    exact hown.2.1
  have he : Ordinary.crosses (Decorated.base (v₀ p)) u ↔ Cuts.present R u i (some a) := by
    rw [Tally.present_iff_cross R (R.index_mem _ _) d hc,hi]
    have h := cross_at hD ω.property hr (ha p hp hown.1).1 hown.1 hlev
    rw [show (src (v₀ p)).1.level.val = u+d.val from hown.2.1] at h
    exact h
  obtain ⟨ha',hb⟩ := live x hx hpos t ht hl a hret p hp hown
  refine ⟨ha'.trans he,?_⟩
  intro hen
  have hcross := ha'.mp hen
  obtain ⟨y,hy,hne⟩ := he.mp hcross
  obtain ⟨c,_,hy'⟩ := mem_image.mp hy
  obtain ⟨j,hj,hj'⟩ := L.owner hx (le_trans (Nat.le_add_right _ _) hc.2.2.1) c
  have hjv := ha j hj hj'.1
  have hyj := ((Tally.owns_iff R hjv hr hj'.2.1 _).mp hj').symm.trans hy'
  have hjp : Tally.owns (v₀ p) (u + d.val) (src (v₀ j)).1.lo := by
    rw [H,R.index_add,hyj,← hi]
    exact (hc.neighbor_meet d.isLt (Nat.mul_div_cancel _ (Nat.two_pow_pos _)) hne).1.symm
  have hjd : (dist) j (!a) = d := by
    dsimp only
    rw [Tally.distance R _ hjv hr hk (some (!a)),hj'.2.1,hyj,hd,Site.range]
    exact (lookup_opposite V.H m u hne).symm
  exact ⟨j,hj,hj'.1,hj'.2.1,hyj.trans (Cuts.dest_eq hne).symm,hb hcross j hj hj'.1 hj'.2.1 hjp hjd⟩

theorem hasWidths_of_splits (hk : Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    (w : L.T → Key n m M)
    (hkey : ∀ t ω, 0 < Layout.Choices.mass L.draws ω t → (src (v₀ t)).2 ≠ none →
      Tally.LocalKey μ hμ mode hn (v₀ t) (w t))
    (live : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      ∀ t : L.T, 0 < x.count t → (src (v₀ t)).2 ≠ none → ∀ a : Bool,
      let u := level P V (v₀ t)
      let d := (dist) t a
      Site.retained (some a) d →
      ∀ p : L.T, 0 < x.count p → Tally.owns (v₀ p) (u+d.val) (src (v₀ t)).1.lo →
      (Placement.enabled (w t).1 (Cuts.switchDownSlot d a) ↔
        Ordinary.crosses (Decorated.base (v₀ p)) u) ∧
      (Ordinary.crosses (Decorated.base (v₀ p)) u →
        ∀ j, 0 < x.count j → (src (v₀ j)).2 ≠ none → level P V (v₀ j) = u →
          Tally.owns (v₀ p) (u+d.val) (src (v₀ j)).1.lo → (dist) j (!a) = d →
          Placement.enabled (w j).1 (Cuts.receiving d a) ∧
          Cuts.pathScales ((atSlot) t) (w t) (Cuts.switchDownSlot d a) =
            Cuts.pathScales ((atSlot) j) (w j) (Cuts.receiving d a))) :
    L.HasWidths :=
  PacketPlan.ReadsWidths.hasWidths L (L.reads_of_splits hk hD w hkey live)

end PacketPlan

end
end IntervalSums.TurnRead.Physical.Build.Closed
