/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifier
public import IntervalSums.OverlapVerificationRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical sites inside an accepted turn derivation

Retain the actual subtree at a verifying tuple. A point in its physical
interval determines the index of the ancestor source, even though the
turn memory stores only a suffix of the index.
-/
namespace IntervalSums.TurnRead
open Classical Decorated Comparison Comparison.Pivot Comparison.Pivot.Band
  Anchor.Subdivision.Witness
noncomputable section

variable {n H D k : ℕ} {A S I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {R : RankData n H}
    {s : State n H D S (Fin (2^k))}
    {v : Tuple P X δ H D (rules k)} {y : Flow.Tree (Tuple P X δ H D (rules k))}

private def AtIndex (R : RankData n H) (s : State n H D S (Fin (2^k)))
    (y : Flow.Tree (Tuple P X δ H D (rules k))) :=
  s.2 ≠ none → ∃ j, R.Canonical (Ordinary.erase (forget y)) s.1.level.val j
    s.1.lo.val (s.1.hi.val+1)

variable [DecidableEq (Tuple P X δ H D (rules k))]

private theorem at_index_occurrence (hy : (grammar P X δ H D (rules k)).Valid s y)
    (hc : AtIndex R s y) (hv : 0 < y.count v) :
    ∃ z, z.top = v ∧ (grammar P X δ H D (rules k)).Valid (src v) z ∧ AtIndex R (src v) z := by
  induction hy with
  | leaf t he =>
    obtain rfl := Flow.Tree.count_leaf_pos.mp hv
    exact ⟨.leaf t,rfl,.leaf t he,hc⟩
  | @unary t a he x hx ih =>
    rcases Flow.Tree.count_unary_pos.mp hv with rfl|hw
    · exact ⟨.unary t x,rfl,.unary t he hx,hc⟩
    refine ih ?_ hw
    obtain ⟨⟨⟨⟨u,m,z⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change pair p q z = .unary a at he
    change Ordinary.Rule _ _ _ u m z at ht
    change Extra (rules k) u m z b p q at ex
    cases ht with
    | stop | split => cases he
    | step => cases ex; cases he; exact fun h => (h rfl).elim
    | left _ h l r =>
      cases ex
      cases he
      obtain ⟨j,hj⟩ := hc (by simp [grammar,src])
      change R.Canonical (.node (u.hi.val+1) (Ordinary.erase (forget x)) .gap)
        u.level.val j u.lo.val (u.hi.val+1) at hj
      rw [h] at hj
      exact fun _ => ⟨2*j,by simpa only [l,r] using hj.children.1⟩
    | right _ h l r =>
      cases ex
      cases he
      obtain ⟨j,hj⟩ := hc (by simp [grammar,src])
      change R.Canonical (.node u.lo.val .gap (Ordinary.erase (forget x)))
        u.level.val j u.lo.val (u.hi.val+1) at hj
      rw [h] at hj
      exact fun _ => ⟨2*j+1,by simpa only [l,r] using hj.children.2⟩
  | @split t a b he x z hx hz ih ih' =>
    rcases Flow.Tree.count_split_pos.mp hv with rfl|hw
    · exact ⟨.split t x z,rfl,.split t he hx hz,hc⟩
    suffices h : AtIndex R a x ∧ AtIndex R b z from hw.elim (ih h.1) (ih' h.2)
    obtain ⟨⟨⟨⟨u,m,w⟩,ht⟩,c,p,q⟩,ex⟩ := t
    change pair p q w = .split a b at he
    change Ordinary.Rule _ _ _ u m w at ht
    change Extra (rules k) u m w c p q at ex
    cases ht with
    | stop | step | left | right => cases he
    | split i _ _ _ h h' l r j j' =>
      cases ex
      cases he
      obtain ⟨d,hd⟩ := hc (by simp [grammar,src])
      change R.Canonical (.node (i.val+1) (Ordinary.erase (forget x)) (Ordinary.erase (forget z)))
        u.level.val d u.lo.val (u.hi.val+1) at hd
      rw [h] at hd
      exact ⟨fun _ => ⟨2*d,by simpa only [l,j,Fin.val_castSucc] using hd.children.1⟩,
        fun _ => ⟨2*d+1,by simpa only [h',r,j',Fin.val_succ] using hd.children.2⟩⟩

variable (hy : (grammar P X δ H D (rules k)).Accepted y)
    (hr : ∀ t, R.r t = rank y t) (hv : 0 < y.count v)
include hy hr hv

theorem canonical_subtree (hl : (src v).2 ≠ none) :
    ∃ z, z.top = v ∧ (grammar P X δ H D (rules k)).Valid (src v) z ∧
      R.Canonical (Ordinary.erase (forget z)) (src v).1.level.val
        (R.index (src v).1.level.val (src v).1.lo) (src v).1.lo.val ((src v).1.hi.val+1) := by
  have hc : AtIndex R (src y.top) y := by
    intro _
    obtain ⟨_,_,hp,_,_⟩ := decode hy
    refine ⟨0,?_⟩
    have hh : (src y.top).1.level.val = H+1 := hy.1.1.1
    have hb : (src y.top).1.lo = 0 := hy.1.1.2.1
    have hu : (src y.top).1.hi = Fin.last n := hy.1.1.2.2.1
    rw [hh,hb,hu,Fin.val_zero,Fin.val_last]
    exact R.canonical_root (hp.1.valid 0) (fun t => (hr t).symm)
  obtain ⟨z,hz,hvalid,htrack⟩ := at_index_occurrence hy.2 hc hv
  obtain ⟨j,hj⟩ := htrack hl
  have ho := Nat.lt_succ_of_le (Ordinary.node_rectangle (forget_valid hvalid)).1
  refine ⟨z,hz,hvalid,?_⟩
  rwa [(hj.fibre (src v).1.lo).mpr ⟨le_rfl,ho⟩]

theorem canonical_site {a h : ℕ} {i : Fin (perfect a).size}
    (ht : MarkRoute.verifies id h (rankTest a h i) v) :
    CanonicalSite id h i (R.block h (R.index h (src v).1.lo)) v := by
  have hl : (src v).2 ≠ none := by
    rcases ht.1 with h|⟨_,hb,_⟩
    · exact Option.isSome_iff_ne_none.mp h.2
    · rw [hb]; simp
  have he : (src v).1.level.val ≤ h := ht.1.elim (fun h => h.1.le)
    (fun ⟨_,_,hp⟩ => hp.1.le)
  obtain ⟨z,hz,hz',hc⟩ := canonical_subtree hy hr hv hl
  refine ⟨ht,z,R,_,hz,hz',hc,?_,?_⟩
  · intro b hb
    rw [id,occupied_memory hy hv hb,← hr]
    rfl
  · rw [← R.index_add,Nat.add_sub_of_le he]

end
end IntervalSums.TurnRead
