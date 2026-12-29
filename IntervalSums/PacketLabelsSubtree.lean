/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsTree
public import IntervalSums.VerifierFibres
public import IntervalSums.CanonicalMemory

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a target label on an actual occurrence

A subtree of the sampled derivation, when projected onto the turn
grammar, has the canonical rank geometry of its interval. The local
continuation reads its low bits. Its initial offset is the suffix of
the stored turns, giving exactly the bucket of the sampled global rank.
-/

namespace IntervalSums.Flow.Tree
variable {A B : Type} {x y : Tree A}

theorem map_mem_subtrees (p : A → B) (h : x ∈ y.subtrees) :
    x.map p ∈ (y.map p).subtrees := by
  induction y with
  | leaf a =>
    simp [subtrees] at h
    simp [h,map,subtrees]
  | unary a y ih =>
    rw [map,subtrees]
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
  | split a y z ih ih' =>
    rw [map,subtrees]
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr ((List.mem_append.mp h).imp ih ih'))

theorem count_top_of_mem_subtrees [DecidableEq A] (h : x ∈ y.subtrees) :
    0 < y.count x.top := by
  induction y with
  | leaf a =>
    simp [subtrees] at h
    subst x
    exact count_top_pos _
  | unary a y ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact count_top_pos _
    · exact count_unary_pos.mpr (Or.inr (ih h))
  | split a y z ih ih' =>
    rcases List.mem_cons.mp h with rfl|h
    · exact count_top_pos _
    · exact count_split_pos.mpr (Or.inr ((List.mem_append.mp h).imp ih ih'))

end IntervalSums.Flow.Tree

namespace IntervalSums.TurnRead
open Classical Decorated Upper.NamedKey Upper.NamedKey.GridFit
noncomputable section

variable {n H D k M q t l : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {R : RankData n H}
    {W : Rules B} {s : State n H D S B}
    {x y : Flow.Tree (Tuple P X δ H D W)}

private def Located (R : RankData n H) (s : State n H D S B)
    (y : Flow.Tree (Tuple P X δ H D W)) :=
  s.2 ≠ none → ∃ j, R.Canonical (Ordinary.erase (forget y)) s.1.level.val j
    s.1.lo.val (s.1.hi.val+1)

private theorem located_mem (hy : (grammar P X δ H D W).Valid s y)
    (hc : Located R s y) (hx : x ∈ y.subtrees) : Located R (src x.top) x := by
  induction hy with
  | leaf u he =>
    simp [Flow.Tree.subtrees] at hx
    subst x
    exact hc
  | @unary u a he y hy ih =>
    rcases List.mem_cons.mp hx with rfl|hw
    · exact hc
    refine ih ?_ hw
    obtain ⟨⟨⟨⟨v,m,z⟩,ht⟩,b,p,r⟩,ex⟩ := u
    change pair p r z = .unary a at he
    change Ordinary.Rule _ _ _ v m z at ht
    change Extra W v m z b p r at ex
    cases ht with
    | stop | split => cases he
    | step => cases ex; cases he; exact fun h => (h rfl).elim
    | left _ h low high =>
      cases ex
      cases he
      obtain ⟨j,hj⟩ := hc (by simp [grammar,src])
      change R.Canonical (.node (v.hi.val+1) (Ordinary.erase (forget y)) .gap)
        v.level.val j v.lo.val (v.hi.val+1) at hj
      rw [h] at hj
      exact fun _ => ⟨2*j,by simpa only [low,high] using hj.children.1⟩
    | right _ h low high =>
      cases ex
      cases he
      obtain ⟨j,hj⟩ := hc (by simp [grammar,src])
      change R.Canonical (.node v.lo.val .gap (Ordinary.erase (forget y)))
        v.level.val j v.lo.val (v.hi.val+1) at hj
      rw [h] at hj
      exact fun _ => ⟨2*j+1,by simpa only [low,high] using hj.children.2⟩
  | @split u a b he y z _ _ ih ih' =>
    rcases List.mem_cons.mp hx with rfl|hw
    · exact hc
    suffices h : Located R a y ∧ Located R b z from
      (List.mem_append.mp hw).elim (ih h.1) (ih' h.2)
    obtain ⟨⟨⟨⟨v,m,w⟩,ht⟩,c,p,r⟩,ex⟩ := u
    change pair p r w = .split a b at he
    change Ordinary.Rule _ _ _ v m w at ht
    change Extra W v m w c p r at ex
    cases ht with
    | stop | step | left | right => cases he
    | split i _ _ _ h h' low high j j' =>
      cases ex
      cases he
      obtain ⟨d,hd⟩ := hc (by simp [grammar,src])
      change R.Canonical (.node (i.val+1) (Ordinary.erase (forget y)) (Ordinary.erase (forget z)))
        v.level.val d v.lo.val (v.hi.val+1) at hd
      rw [h] at hd
      exact ⟨fun _ => ⟨2*d,by simpa only [low,j,Fin.val_castSucc] using hd.children.1⟩,
        fun _ => ⟨2*d+1,by simpa only [h',high,j',Fin.val_succ] using hd.children.2⟩⟩

theorem canonical_mem_subtrees (hy : (grammar P X δ H D W).Accepted y)
    (hr : ∀ a, R.r a = rank y a) (hx : x ∈ y.subtrees) (hl : (src x.top).2 ≠ none) :
    let v := (src x.top).1
    R.Canonical (Ordinary.erase (forget x)) v.level.val (R.index v.level.val v.lo)
        v.lo.val (v.hi.val+1) := by
  have hc : Located R (src y.top) y := by
    intro _
    obtain ⟨_,_,hp,_,_⟩ := decode hy
    refine ⟨0,?_⟩
    have hh : (src y.top).1.level.val = H+1 := hy.1.1.1
    have hb : (src y.top).1.lo = 0 := hy.1.1.2.1
    have hu : (src y.top).1.hi = Fin.last n := hy.1.1.2.2.1
    rw [hh,hb,hu,Fin.val_zero,Fin.val_last]
    exact R.canonical_root (hp.1.valid 0) (fun a => (hr a).symm)
  obtain ⟨j,hj⟩ := located_mem hy.2 hc hx hl
  obtain ⟨u,hu⟩ := List.mem_iff_get.mp hx
  have hv := Flow.Tree.valid_subtree hy.2 u
  change (grammar P X δ H D W).Valid (src (y.subtrees.get u).top) (y.subtrees.get u) at hv
  rw [hu] at hv
  have ho := Nat.lt_succ_of_le (Ordinary.node_rectangle (forget_valid hv)).1
  dsimp only
  rwa [(hj.fibre (src x.top).1.lo).mpr ⟨le_rfl,ho⟩]

def subtreeCurve (x : Flow.Tree (Tuple P X δ H D W)) (hm : 0 < M) : Target.Curve n M :=
  Target.treeCurve n (Ordinary.erase (forget x)) (src x.top).1.level.val hm

section
variable {x x' y : Flow.Tree (Tuple P X δ H D (rules k))}
    (L : Levels I H) (weight : Z → ℝ) (p : PatternRoles.Pattern)
    (hy : (grammar P X δ H D (rules k)).Accepted y)
include hy

theorem eval_subtreeCurve (hx : x ∈ y.subtrees) (hl : (src x.top).2 ≠ none)
    (hq : 2^t ∣ q) (hk : t ≤ k) (hm : 0 < q / 2^t)
    (z : Target.Record Z q l)
    (ha : (src x.top).1.lo ≤ Target.pos P z ∧ Target.pos P z ≤ (src x.top).1.hi) :
    Target.eval P L weight p (Target.offset q t ((src x.top).2.getD (Turns.memory k 0)))
        (subtreeCurve x hm) z =
      Target.band P L weight p (Target.bucket q ((src x.top).1.level.val+t)
        (rank y (Target.pos P z))) z := by
  have hv := (Decorated.decode hy).choose_spec.2.1.1.valid 0
  let R : RankData n H := ⟨rank y,fun _ j ij => hv.mono (Nat.zero_le _) ij j.isLt,
    fun i => by simpa using! (hv.bounds.2 _ (Nat.zero_le _) i.isLt).2⟩
  have hr (a : Fin (n+1)) : R.r a = rank y a := rfl
  have hc := canonical_mem_subtrees hy hr hx hl
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hl
  have he := occupied_memory hy (Flow.Tree.count_top_of_mem_subtrees hx) hb
  rw [hb,Option.getD_some,he]
  exact Target.eval_treeCurve P L weight p hc hq hk hm z ⟨ha.1,Nat.lt_succ_of_le ha.2⟩

theorem eval_subtreeCurve_eq (hx : x ∈ y.subtrees) (hx' : x' ∈ y.subtrees)
    (hl : (src x.top).2 ≠ none) (hl' : (src x'.top).2 ≠ none)
    (he : (src x.top).1.level.val = (src x'.top).1.level.val+1)
    (hq : 2^(t+1) ∣ q) (hk : t+1 ≤ k)
    (hm : 0 < q / 2^t) (hm' : 0 < q / 2^(t+1))
    (z : Target.Record Z q l)
    (ha : (src x.top).1.lo ≤ Target.pos P z ∧ Target.pos P z ≤ (src x.top).1.hi)
    (ha' : (src x'.top).1.lo ≤ Target.pos P z ∧ Target.pos P z ≤ (src x'.top).1.hi) :
    Target.eval P L weight p (Target.offset q t ((src x.top).2.getD (Turns.memory k 0)))
        (subtreeCurve x hm) z =
      Target.eval P L weight p (Target.offset q (t+1) ((src x'.top).2.getD (Turns.memory k 0)))
        (subtreeCurve x' hm') z := by
  rw [eval_subtreeCurve L weight p hy hx hl
        (dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ t)) hq) (Nat.le_of_succ_le hk) hm z ha,
    eval_subtreeCurve L weight p hy hx' hl' hq hk hm' z ha',he,
    show (src x'.top).1.level.val+1+t = (src x'.top).1.level.val+(t+1) by omega]

end

end
end IntervalSums.TurnRead
