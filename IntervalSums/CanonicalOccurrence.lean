/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockFold
public import IntervalSums.DecoratedCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical blocks at tagged tuple occurrences

The erased tree remembers the physical split cut, including either
orientation of a gap. Successive zero arcs inside a leaf have no label
after the first tuple and therefore create no further canonical blocks.
-/
namespace IntervalSums.Decorated
noncomputable section

variable {n H D : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {s : State n H D S B} {R : RankData n H}
    {v : Tuple P X δ H D W} {y : Flow.Tree (Tuple P X δ H D W)}

def pivotAt (t : Tuple P X δ H D W) :=
  match Ordinary.move (base t) with
  | .left => (src t).1.hi.val+1
  | .right => (src t).1.lo.val
  | .take i _ => if (src t).1.level.val = 0 then (src t).1.lo.val else i.val+1
  | .stop => (src t).1.lo.val

private theorem pivot_top (hy : (grammar P X δ H D W).Valid s y) :
    pivotAt y.top = (match Ordinary.erase (forget y) with
      | .node p _ _ => p
      | _ => (src y.top).1.lo.val) := by
  cases hy with
  | leaf t he | unary t he _ | split t he _ _ =>
    obtain ⟨⟨⟨⟨u,m,k⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change Ordinary.Rule _ _ _ u m k at ht
    cases ht <;>
      simp [grammar,kids,base,pair,Ordinary.kids,Ordinary.src,Ordinary.move,
        Flow.Tree.top,pivotAt,forget,Ordinary.erase, *] at he ⊢

private def Tracked (R : RankData n H) (s : State n H D S B)
    (y : Flow.Tree (Tuple P X δ H D W)) :=
  s.2 ≠ none → ∃ j, R.Canonical (Ordinary.erase (forget y))
    s.1.level.val j s.1.lo.val (s.1.hi.val+1)

private theorem tracked_unary {t : Tuple P X δ H D W}
    (he : kids t = .unary s) (hc : Tracked R (src t) (.unary t y)) :
    Tracked R s y := by
  obtain ⟨⟨⟨⟨u,m,k⟩,ht⟩,b,p,q⟩,ex⟩ := t
  change pair p q k = .unary s at he
  change Ordinary.Rule _ _ _ u m k at ht
  change Extra W u m k b p q at ex
  cases ht with
  | stop | split => cases he
  | step => cases ex; cases he; exact fun h => (h rfl).elim
  | left v h l r =>
    cases ex
    cases he
    intro _
    obtain ⟨j,hj⟩ := hc (by simp)
    change R.Canonical (.node (u.hi.val+1) (Ordinary.erase (forget y)) .gap)
      u.level.val j u.lo.val (u.hi.val+1) at hj
    rw [h] at hj
    exact ⟨2*j,by simpa only [l,r] using hj.children.1⟩
  | right v h l r =>
    cases ex
    cases he
    intro _
    obtain ⟨j,hj⟩ := hc (by simp)
    change R.Canonical (.node u.lo.val .gap (Ordinary.erase (forget y)))
      u.level.val j u.lo.val (u.hi.val+1) at hj
    rw [h] at hj
    exact ⟨2*j+1,by simpa only [l,r] using hj.children.2⟩

private theorem tracked_split {t : Tuple P X δ H D W}
    {u : State n H D S B} {z : Flow.Tree (Tuple P X δ H D W)}
    (he : kids t = .split s u) (hc : Tracked R (src t) (.split t y z)) :
    Tracked R s y ∧ Tracked R u z := by
  obtain ⟨⟨⟨⟨a,m,k⟩,ht⟩,b,p,q⟩,ex⟩ := t
  change pair p q k = .split s u at he
  change Ordinary.Rule _ _ _ a m k at ht
  change Extra W a m k b p q at ex
  cases ht with
  | stop | step | left | right => cases he
  | split i _ v w h h' l r j j' =>
    cases ex
    cases he
    obtain ⟨c,hc⟩ := hc (by simp)
    change R.Canonical (.node (i.val+1) (Ordinary.erase (forget y)) (Ordinary.erase (forget z)))
      a.level.val c a.lo.val (a.hi.val+1) at hc
    rw [h] at hc
    constructor
    · exact fun _ => ⟨2*c,by simpa only [l,j,Fin.val_castSucc] using hc.children.1⟩
    · exact fun _ => ⟨2*c+1,by simpa only [h',r,j',Fin.val_succ] using hc.children.2⟩

variable [DecidableEq (Tuple P X δ H D W)]

private theorem tracked_occurrence (hy : (grammar P X δ H D W).Valid s y)
    (hc : Tracked R s y) (hv : 0 < y.count v) :
    ∃ z, z.top = v ∧ (grammar P X δ H D W).Valid (src v) z ∧ Tracked R (src v) z := by
  induction hy with
  | leaf t he =>
    by_cases h : t = v
    · subst v
      exact ⟨.leaf t,rfl,.leaf t he,hc⟩
    simp [Flow.Tree.count,Flow.Tree.total,h] at hv
  | @unary t a he x hx ih =>
    by_cases h : t = v
    · subst v
      exact ⟨.unary t x,rfl,.unary t he hx,hc⟩
    apply ih (tracked_unary he hc)
    simpa only [Flow.Tree.count,Flow.Tree.total,if_neg h,zero_add] using hv
  | @split t a b he x z hx hz ih ih' =>
    by_cases h : t = v
    · subst v
      exact ⟨.split t x z,rfl,.split t he hx hz,hc⟩
    obtain ⟨hl,hr⟩ := tracked_split he hc
    have hh : 0 < x.count v + z.count v := by
      simpa only [Flow.Tree.count,Flow.Tree.total,if_neg h,zero_add] using hv
    rcases lt_or_ge 0 (x.count v) with hp|hp
    · exact ih hl hp
    · exact ih' hr (by linarith)

theorem canonical_occurrence (hy : (grammar P X δ H D W).Accepted y)
    (hr : ∀ t : Fin (n+1), (Ordinary.erase (forget y)).decode (H+1) 0 t.val = R.r t)
    (hv : 0 < y.count v) (hb : (src v).2 ≠ none) :
    ∃ T j, R.Canonical T (src v).1.level.val j (src v).1.lo.val ((src v).1.hi.val+1) ∧
      (src v).1.lo.val < (src v).1.hi.val+1 ∧
      pivotAt v = (match T with | .node p _ _ => p | _ => (src v).1.lo.val) := by
  have hc : Tracked R (src y.top) y := by
    intro _
    obtain ⟨_,_,hp,_,_⟩ := decode hy
    refine ⟨0,?_⟩
    have hh : (src y.top).1.level.val = H+1 := hy.1.1.1
    have hl : (src y.top).1.lo = 0 := hy.1.1.2.1
    have hu : (src y.top).1.hi = Fin.last n := hy.1.1.2.2.1
    rw [hh,hl,hu,Fin.val_zero,Fin.val_last]
    exact R.canonical_root (hp.1.valid 0) hr
  obtain ⟨z,hz,hvalid,htrack⟩ := tracked_occurrence hy.2 hc hv
  obtain ⟨j,hj⟩ := htrack hb
  refine ⟨_,j,hj,Nat.lt_succ_of_le (Ordinary.node_rectangle (forget_valid hvalid)).1,?_⟩
  have h := pivot_top hvalid
  rw [hz] at h
  exact h

end
end IntervalSums.Decorated
