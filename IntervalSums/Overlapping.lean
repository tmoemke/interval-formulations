/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotDeletion
public import IntervalSums.Overlay
public import IntervalSums.WideAllocation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Several overlapping lists of one description

At a tuple different grids, ports or roles may ask for the same pivot.
Read each distinct pivot just once. The request fits into the union of
the original list budgets even though a pivot can occur in many lists.
The marginal on an edge is obtained by restricting this one execution.
-/

namespace IntervalSums.Comparison.Pivot
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C I : Type} [Fintype I]

structure Caps (I : Type) (a : ℕ) where
  size : I → ℕ
  extra : I → ℕ
  pos : ∀ i, 0 < size i
  enough : ∀ i, 2^a ≤ size i * 2^(extra i)

variable (B : Bins d m) (t : Seed U hU) (F : Scale x m a b s)
    (A : Caps I a) (K : I → Finset (Fin x.size))

def combined (K : I → Finset (Fin x.size)) := univ.biUnion K

def pieces (x : Requests) (s b U : ℕ) (A : Caps I a) (i : I) :=
  Budget.wide x.size (walks s b) (walks (A.size i) (A.extra i))
    (picks (A.size i) (A.extra i)) (Nat.clog 2 U) (steps U)

abbrev packets (x : Requests) (s b U : ℕ) (A : Caps I a) :=
  overlay (pieces x s b U A)

def Within (A : Caps I a) (K : I → Finset (Fin x.size)) :=
  ∀ i, (K i).card ≤ A.size i

theorem kept_combined (j : Fin x.size) :
    j ∈ x.kept (combined K) ↔ ∃ i, j ∈ x.kept (K i) := by
  constructor
  · intro h
    obtain ⟨k,hk,hj⟩ := x.mem_kept.mp h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
    exact ⟨i,x.mem_kept.mpr ⟨k,hi,hj⟩⟩
  rintro ⟨i,hi⟩
  exact x.kept_mono (fun k hk => mem_biUnion.mpr ⟨i,mem_univ _,hk⟩) hi

theorem covered (hK : Within A K) (hn : (combined K).card ≤ s)
    (D : Finset (Budget.Name x.size (walks s b) × Slot (steps U)))
    (z : Replies x.size (walks s b) U) :
    record (probes B t F (combined K) hn) D z ∈ Padding.family (packets x s b U A) := by
  let c := retain B t F (combined K) hn
  let f := feedback x B t z
  apply Padding.mem_family.mpr
  apply mem_overlay _ _ (fun i => viewSlots x s b U (K i))
  · intro j hj
    have hu : j.1.1 ∈ x.kept (combined K) := by
      by_contra hn'
      have hi : j.1 ∉ Budget.active (walks s b) (c.lengths z) := by
        simp [Budget.active,c,retain,selected,hn']
      apply hj
      change Padding.strip (record (c.ask (Nat.clog 2 U)) D z) j = none
      by_cases hj' : j ∈ D <;> simp [Padding.strip,record,hj',Budget.Cut.ask,hi]
    obtain ⟨i,hi⟩ := (kept_combined K _).mp hu
    exact ⟨i,by simp [viewSlots,hi]⟩
  intro i
  have hn' := x.selected_bound (K i) f F.height (Nat.zero_le m)
    (by simpa using F.span) (hK i) (A.pos i) (A.enough i)
  have hc : (univ.filter fun j => 0 < x.selected 0 m (K i) f j).card ≤ picks (A.size i) (A.extra i) := by
    apply le_trans _ (x.kept_bound (K i) F.height (hK i) (A.pos i) (A.enough i))
    apply card_le_card
    intro j hj
    by_contra h
    simpa [selected,h] using (mem_filter.mp hj).2
  have same (j : Fin x.size) (hj : j ∈ x.kept (K i)) :
      c.lengths z j = x.selected 0 m (K i) f j := by
    have hu := (kept_combined K j).mpr ⟨i,hj⟩
    simp [c,retain,selected,f,hj,hu]
  apply Budget.wide_member _ hn' hc
  · intro j hj
    have hu : j.1 ∈ x.kept (K i) := by
      by_contra he
      simp [Budget.active,selected,he] at hj
    have hi : j ∈ Budget.active (walks s b) (c.lengths z) := by
      simpa only [Budget.active,mem_filter,same j.1 hu] using hj
    convert script_mem (Nat.clog 2 U) (c.tapes j) (c.choose z j) (row D j) (fun u => z (j,u)) using 1
    funext u
    have hmem : (j,u) ∈ viewSlots x s b U (K i) := by simp [viewSlots,hu]
    by_cases h : (j,u) ∈ D <;>
      simp only [if_pos hmem,Padding.strip,record,h,if_true,if_false,mem_row,probes,
        Budget.Cut.ask,show j ∈ Budget.active (walks s b) ((retain B t F (combined K) hn).lengths z) from hi]
    rfl
  · intro j hj u
    by_cases hu : j.1 ∈ x.kept (K i)
    · have hnot : j ∉ Budget.active (walks s b) (c.lengths z) := by
        simpa only [Budget.active,mem_filter,same j.1 hu] using hj
      have hi : (j,u) ∈ viewSlots x s b U (K i) := by simp [viewSlots,hu]
      rw [if_pos hi]
      change Padding.strip (record (c.ask (Nat.clog 2 U)) D z) (j,u) = none
      by_cases h : (j,u) ∈ D <;> simp [Padding.strip,record,h,Budget.Cut.ask,hnot]
    · simp [viewSlots,hu]

theorem packets_card (x : Requests) (s b U : ℕ) (A : Caps I a) :
    (packets x s b U A).card ≤
      ∏ i, (Budget.sparse x.size (walks (A.size i) (A.extra i))
        (picks (A.size i) (A.extra i)) (Nat.clog 2 U) (steps U)).card :=
  (overlay_card _).trans (prod_le_prod' (fun _ _ => Budget.wide_le_sparse ..))

variable {W : Table C} {zero : C}
    {entry : Budget.Entry x.size (walks s b) (steps U) → C}

/-- The retained part may contain positions from several lists,
including a pivot which appears in more than one of them. -/
theorem marginal (hz : W.mass zero = 0) (hw : Allows W entry (packets x s b U A))
    (hK : Within A K) (hn : (combined K).card ≤ s)
    (J : Finset (Fin x.size)) (hj : J ⊆ combined K)
    (z : Replies x.size (walks s b) U) :
    (∑ y ∈ completions (viewSlots x s b U J) z,
      W.mass (Padding.pack 0 entry zero (record (probes B t F (combined K) hn) univ y))) =
    W.mass (Padding.pack 0 entry zero
      (record (probes B t F J ((card_le_card hj).trans hn)) (viewSlots x s b U J) z)) := by
  let c := retain B t F (combined K) hn
  rw [← agree B t F _ hn hj]
  exact Padding.marginal 0 hz hw (c.causal_ask _) c.decreases
    (covered B t F A K hK hn) (c.closed (closed B t F (combined K) J hn)) z

end
end IntervalSums.Comparison.Pivot
