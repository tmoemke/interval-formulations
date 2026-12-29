/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalSlot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage of a stored row by the padded test alphabet

In the absence of a physical source the old row is a nonnegative
constant. The symbol omitting this slot represents that constant up to
a nonnegative factor. Hence impossible contexts require no search for
a matching tree.
-/
namespace IntervalSums.Signed.Gram
open Classical Finset Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Comparison.Pivot.Band Anchor.Subdivision Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {T Ω J : Type} (x : Ω → Flow.Tree T) (g : Ω → Prop)

def Offered (A : J → Test T) (f : Ω → ℝ) :=
  ∃ (j : J) (c : ℝ), 0 ≤ c ∧ ∀ ω, g ω → f ω = c * ((A j).eval (x ω) : ℝ)

def jointTest [Fintype J] [DecidableEq J] {L : J → Type} (A : ∀ i, L i → Test T) (p : ∀ i, L i) : Test T :=
  test (productOf fun i => (A i (p i)).read)

theorem offered_joint [Fintype J] [DecidableEq J] {L : J → Type} (A : ∀ i, L i → Test T) (f : J → Ω → ℝ)
    (h : ∀ i, Offered x g (A i) (f i)) :
    Offered x g (jointTest A) (fun ω => ∏ i, f i ω) := by
  unfold Offered at h
  choose p c hc he using h
  refine ⟨p,∏ i, c i,prod_nonneg fun i _ => hc i,fun ω hω => ?_⟩
  have hh : (jointTest A p).eval (x ω) = ∏ i, (A i (p i)).eval (x ω) :=
    productOf_value _ _
  rw [hh,Rat.cast_prod,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => he i ω hω

theorem joint_bits [Fintype J] [DecidableEq J] {L : J → Type} (A : ∀ i, L i → Test T)
    (h : ∀ i u, Bits (A i u).read) (p : ∀ i, L i) :
    Bits (jointTest A p).read := Bits.productOf (fun i => h i (p i))

theorem joint_states [Fintype J] [DecidableEq J] {L : J → Type} (A : ∀ i, L i → Test T) (d : J → ℕ)
    (h : ∀ i u, (A i u).states ≤ 2 ^ d i) (p : ∀ i, L i) :
    (jointTest A p).states ≤ 2 ^ ∑ i, d i := by
  change Fintype.card (∀ i, (A i (p i)).State) ≤ _
  rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun i _ => h i _

namespace SlotPlan
variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M m : ℕ} {j : Fin (IntervalSums.Full.cap m)}
    (p : SlotPlan n M j) (B : Allocation (m-j.val/2))
    (y : Ω → Flow.Tree (Decor P X δ H E (TurnRead.rules k))) (a : Origin M Ω j)

theorem offered_const (c : ℝ) (hc : 0 ≤ c) :
    Offered y g (p.read B) (fun _ => c) :=
  ⟨none,c,hc,fun ω _ => by rw [read_none,Test.eval_fixed,Rat.cast_one,mul_one]⟩

def Covers :=
  ∀ C : Allocation (m-j.val/2), 0 < C.selected →
    ∀ c, Offered y g (p.read C) (fun ω => physical C a.H a.W a.hz a.seed ω c)

theorem covers_const (ha : ∀ ω ω', g ω → g ω' → a.z ω = a.z ω') :
    p.Covers g y a := by
  intro B _ c
  by_cases h : ∃ ω, g ω
  · obtain ⟨ω,hω⟩ := h
    cases c with
    | none => exact p.offered_const g B y 0 le_rfl
    | some u =>
      let w : Slice.Row (m-j.val/2) (D M j.val) a.H.d a.H.f a.H.c B.selected B.excess
          (U M j.val) := u
      rw [show (fun ξ => physical B a.H a.W a.hz a.seed ξ (some u)) =
          (fun ξ => Indexed.compress ((a.W ξ).rows (a.hz ξ) B.selected B.excess a.seed)
            (some w)) from rfl]
      simp_rw [w.compressed]
      let c : ℝ := if w.supports (a.g ω) (Slice.counts _ (a.z ω) w.sites) ∧
        ∀ i < (perfect (m-j.val/2)).size, w.replies a.seed i (a.z ω i) then 1 else 0
      refine ⟨none,c,ite_nonneg zero_le_one le_rfl,fun ξ hξ => ?_⟩
      rw [read_none,Test.eval_fixed,Rat.cast_one,mul_one]
      unfold c
      dsimp only
      rw [ha ω ξ hω hξ,(a.W ω).scale,(a.W ξ).scale]
  exact ⟨none,0,le_rfl,fun ω hω => (h ⟨ω,hω⟩).elim⟩

theorem covers_block (R : Ω → RankData n H)
    (hx : ∀ ω, g ω → (grammar P X δ H E (TurnRead.rules k)).Accepted (y ω))
    (hr : ∀ ω, g ω → ∀ i, TurnRead.rank (y ω) i = (R ω).r i)
    (hk : m-j.val/2 ≤ k) (hh : ∀ ω, g ω → p.header = a.H)
    (ht : p.seed = a.seed) (hp : ∀ ω, g ω → p.Captures a ω (R ω)) :
    p.Covers g y a := by
  intro B hb c
  by_cases h : ∃ ω, g ω
  · obtain ⟨ξ,hξ⟩ := h
    cases c with
    | none => exact p.offered_const g B y 0 le_rfl
    | some w =>
      refine ⟨some ((hh ξ hξ).symm ▸ w),1,zero_le_one,fun ω hω => ?_⟩
      rw [one_mul]
      exact (p.read_eval B a (hx ω hω) (hr ω hω) hb (hh ξ hξ) ht hk ω (hp ω hω) w).symm
  exact ⟨none,0,le_rfl,fun ω hω => (h ⟨ω,hω⟩).elim⟩

end SlotPlan
end IntervalSums.Signed.Gram
