/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OrdinaryBuild
public import IntervalSums.OrdinarySound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The ordinary transition LP

The compact flow realizes exactly the convex hull of accepted letter
indicators. In addition every derivation supplies a permitted rank tree,
and every exact shift is realized. Score observations can be attached to
this grammar without changing its local gap or automaton tests.
-/
namespace IntervalSums.Ordinary
open Flow
noncomputable section
open Classical

variable {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}

def indicator (ia : Fin n × A) (t : Tuple P X δ H D) : ℝ :=
  emit (fun j b => if j = ia.1 ∧ b = ia.2 then 1 else 0) t

theorem indicators {y : Flow.Tree (Tuple P X δ H D)} {x : Word n A}
    (hc : ∀ f, y.total (emit f) = ∑ i, f i (x i)) (ia : Fin n × A) :
    y.total (indicator ia) = letters x ia := by
  unfold indicator
  change y.total (emit _) = _
  rw [hc]
  simp [letters,ite_and]

theorem derivation_iff (hD : 0 < D) (x : Word n A) (T : Marks.Tree) :
    (∃ y : Flow.Tree (Tuple P X δ H D), (grammar P X δ H D).Accepted y ∧
        erase y = T ∧ ∀ ia, y.total (indicator ia) = letters x ia) ↔
      P.Accepted x ∧ Marks.Tree.Permitted D δ (steps X x) n H T := by
  constructor
  · rintro ⟨y,hy,rfl,hc⟩
    obtain ⟨w,hw,hp,he⟩ := sound hy
    have hx : w = x := by
      ext i
      have hh := (indicators he (i,x i)).symm.trans (hc (i,x i))
      by_contra hn
      simp [letters,hn] at hh
    subst w
    exact ⟨hw,hp⟩
  · rintro ⟨hx,hp⟩
    obtain ⟨y,hy,he,hc⟩ := complete hD hx hp
    exact ⟨y,hy,he,indicators hc⟩

variable [Fintype I] {ε : ℝ} (P : Instance n A S I Z) (U : Scale.Reduction n (Scale.scales P) ε)

def integerTable (i : Fin n) (a : A) := U.unit (P.contribution i a)

abbrev OrdinaryTuple := Tuple P (integerTable P U) (ε/8) U.H (Scale.digits ε)
abbrev ordinary := grammar P (integerTable P U) (ε/8) U.H (Scale.digits ε)

theorem exact_shift (hε : 0 < ε) (hε' : ε ≤ 1) {x : Word n A} (hx : P.Accepted x)
    {c : ℕ} (hc : c < 2^U.H) :
    ∃ y : Flow.Tree (OrdinaryTuple P U), (ordinary P U).Accepted y ∧
      (∀ ia, y.total (indicator ia) = letters x ia) ∧
      ∃ hp : Scale.permitted P U x (erase y),
        ∀ t, (Scale.decoded hp).r t = (Scale.ranks P U x).r t + c := by
  obtain ⟨T,hp,hr⟩ := Scale.exact_tree P U x hε hε' hc
  obtain ⟨y,hy,he,hcost⟩ := complete (X := integerTable P U) (H := U.H) (δ := ε/8)
    (T := T) (Scale.digits_pos hε hε') hx hp
  refine ⟨y,hy,indicators hcost,?_⟩
  rw [he]
  exact ⟨hp,hr⟩

theorem decoded_error (hε : 0 < ε) (hε' : ε ≤ 1)
    {y : Flow.Tree (OrdinaryTuple P U)} (hy : (ordinary P U).Accepted y) :
    ∃ x : AcceptedWord P, (∀ ia, y.total (indicator ia) = letters x.val ia) ∧
      ∃ hp : Scale.permitted P U x.val (erase y), ∀ d,
        |P.value x.val d - (Scale.decoded hp).checked P (Scale.levels P U) d| ≤ 3 * ε / 8 := by
  obtain ⟨x,hx,hp,hcost⟩ := sound hy
  exact ⟨⟨x,hx⟩,indicators hcost,hp,Scale.checked_error P U x hε hε' hp⟩

theorem encodes (hε : 0 < ε) (hε' : ε ≤ 1) :
    Flow.Encodes (ordinary P U) indicator (fun ia (x : AcceptedWord P) => letters x.val ia) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,_,hc⟩ := sound hy
    exact ⟨⟨x,hx⟩,indicators hc⟩
  · intro x
    obtain ⟨y,hy,hc,_⟩ := exact_shift P U hε hε' x.property (Nat.two_pow_pos U.H)
    exact ⟨y,hy,hc⟩

variable [Fintype S] [Fintype A]

def projection : Set ((Fin n × A) → ℝ) :=
  {z | ∃ ρ m, (ordinary P U).Feasible ρ m ∧
    ∀ ia, ∑ t, m t * indicator ia t = z ia}

/-- Exact letter projection even though additional permitted trees may
have different rank readings for the same word. -/
theorem projection_eq (hε : 0 < ε) (hε' : ε ≤ 1) :
    projection P U = convexHull ℝ (Set.range (fun x : AcceptedWord P => letters x.val)) := by
  rw [← Lift.simplex_proj]
  have h := encodes P U hε hε'
  ext z
  constructor
  · rintro ⟨ρ,m,hm,hz⟩
    obtain ⟨q,hq,hs,he⟩ := h.decode _ _ _ hm
    refine ⟨q,⟨hq,hs,fun i => i.elim⟩,?_⟩
    ext ia
    simpa only [Lift.mean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (he ia).symm.trans (hz ia)
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨ρ,m,hm,he⟩ := h.encode _ _ _ q hq.nonneg hq.total
    refine ⟨ρ,m,hm,fun ia => ?_⟩
    simpa only [Lift.mean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he ia

theorem transition_bound (hε : 0 < ε) (hε' : ε ≤ 1) :
    Fintype.card (OrdinaryTuple P U) ≤
      tupleBound n U.H (Scale.digits ε) (Fintype.card S) (Fintype.card A) :=
  tuples (Scale.digits_pos hε hε')

end
end IntervalSums.Ordinary
