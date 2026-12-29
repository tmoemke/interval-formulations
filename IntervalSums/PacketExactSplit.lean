/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactGaps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Neighbor occupancy across a split is determined by the ordinary tuple
-/
namespace IntervalSums.Ordinary
open RankData
variable {n H D h t j : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {R : RankData n H}
    {s : State n H D S} {y : Flow.Tree (Tuple P X δ H D)}

def crosses (v : Tuple P X δ H D) (h : ℕ) :=
  match kids v with
  | .split a b => a.right.val < 2^h ∧ b.left.val < 2^h
  | _ => False

theorem crosses_iff (hD : 0 < D) (hy : (grammar P X δ H D).Valid s y)
    (hc : R.Canonical (erase y) (h+t+1) j s.lo.val (s.hi.val+1))
    (hh : s.level.val = h+t+1) :
    crosses y.top h ↔ R.Cross h t j := by
  cases hy with
  | leaf v he =>
    obtain ⟨⟨a,m,k⟩,ht⟩ := v
    change k = .leaf at he
    subst k
    change a.level.val = _ at hh
    dsimp only at ht
    cases ht with
    | stop ho => omega
  | unary v he _ =>
    obtain ⟨⟨a,m,k⟩,ht⟩ := v
    change k = .unary _ at he
    subst k
    change a.level.val = _ at hh
    apply iff_of_false id
    intro he
    obtain ⟨hl,hr⟩ := cross_children he
    dsimp only at ht
    cases ht with
    | step => omega
    | left =>
      change R.Canonical (.node (a.hi.val+1) _ .gap) _ _ a.lo.val (a.hi.val+1) at hc
      exact (lt_irrefl _) (hc.children.2.occupied.mp hr)
    | right =>
      change R.Canonical (.node a.lo.val .gap _) _ _ a.lo.val (a.hi.val+1) at hc
      exact (lt_irrefl _) (hc.children.1.occupied.mp hl)
  | @split v p q he _ _ hy hz =>
    obtain ⟨⟨a,m,k⟩,ht⟩ := v
    change k = .split _ _ at he
    subst k
    change a.level.val = _ at hh
    dsimp only at ht
    cases ht with
    | split i b _ _ hv hw l r e e' =>
      obtain ⟨_,_,hl⟩ := reads (fun _ => b) hy
      obtain ⟨_,_,hr⟩ := reads (fun _ => b) hz
      have hh' : p.level.val = h+t := by omega
      change R.Canonical (.node (i.val+1) _ _) _ _ a.lo.val (a.hi.val+1) at hc
      have h₁ := hc.children.1
      have h₂ := hc.children.2
      have hhi : p.hi.val+1 = i.val+1 := by rw [e]; rfl
      have hlo : q.lo.val = i.val+1 := by rw [e']; rfl
      rw [← hhi,← l] at h₁
      rw [← hlo,← r] at h₂
      change p.right.val < 2^h ∧ q.left.val < 2^h ↔ R.Cross h t j
      have hl' := congrArg Prod.snd hl.gaps
      have hr' := congrArg Prod.fst hr.gaps
      rw [hh'] at hl'
      rw [hw,hh'] at hr'
      unfold RankData.Cross
      rw [h₁.last_occupied (Nat.lt_succ_of_le hl.ordered) hD,
        h₂.first_occupied (Nat.lt_succ_of_le hr.ordered) hD,← hl',← hr']
      rfl

end IntervalSums.Ordinary

namespace IntervalSums.TurnRead
open RankData Decorated
variable {n H D h t k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {R : RankData n H}
    {v : Tuple P X δ H D (rules k)} {y : Flow.Tree (Tuple P X δ H D (rules k))}
    [DecidableEq (Tuple P X δ H D (rules k))]

theorem cross_at (hD : 0 < D) (hy : (grammar P X δ H D (rules k)).Accepted y)
    (hr : ∀ i, R.r i = rank y i) (hv : 0 < y.count v) (hl : (src v).2 ≠ none)
    (hh : (src v).1.level.val = h+t+1) :
    Ordinary.crosses (Decorated.base v) h ↔ R.Cross h t (R.index (src v).1.level.val (src v).1.lo) := by
  obtain ⟨z,ht,hz,hc⟩ := canonical_subtree hy hr hv hl
  have he : (forget z).top = Decorated.base v := by rw [← ht]; cases z <;> rfl
  rw [← he]
  exact Ordinary.crosses_iff hD (forget_valid hz)
    (show R.Canonical (Ordinary.erase (forget z)) (h+t+1) (R.index (src v).1.level.val (src v).1.lo)
      (src v).1.lo.val ((src v).1.hi.val+1) from by rw [← hh]; exact hc) hh

end IntervalSums.TurnRead
