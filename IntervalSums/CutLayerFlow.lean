/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLayer
public import IntervalSums.Lift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A unit flow on the expanded layers

The LP uses one variable for each transition in each layer. We decompose
a unit flow by taking a positive path, subtracting its minimum mass and
renormalizing the remainder. The support strictly decreases. This works
also with a single layer, where both boundary conditions apply.
-/

namespace IntervalSums.CutGraph.Layered

open Finset
noncomputable section
variable {V G X : Type} {n : ℕ} (F : Layered V G n)

abbrev Marginal (G : Type) (n : ℕ) := Fin (n+1) → G → ℝ

def Usable (j : Fin (n+1)) (e : G) : Prop :=
  F.allowed j e ∧ (j = 0 → F.start e) ∧ (j = Fin.last n → F.final e)

variable [Fintype G] [DecidableEq V]

structure UnitFlow (z : Marginal G n) : Prop where
  nonneg : ∀ j e, 0 ≤ z j e
  total : ∀ j, ∑ e, z j e = 1
  support : ∀ j e, ¬ F.Usable j e → z j e = 0
  balance : ∀ (j : Fin n) (v : V),
    ∑ e ∈ univ.filter (fun e => F.dst e = v), z j.castSucc e =
    ∑ e ∈ univ.filter (fun e => F.src e = v), z j.succ e

def incidence (p : Fin (n+1) → G) : Marginal G n := by
  classical
  exact fun j e => if e = p j then 1 else 0

variable {F} {z : Marginal G n}

omit [Fintype G] in
theorem incidence_eq (p : Fin (n+1) → G) (j : Fin (n+1)) (e : G) [DecidableEq G] :
    incidence p j e = if e = p j then 1 else 0 := by
  unfold incidence
  split_ifs <;> rfl

theorem unit_incidence {p : Fin (n+1) → G} (hp : F.Legal p) :
    F.UnitFlow (incidence p) := by
  classical
  constructor
  · intro j e
    rw [incidence_eq]
    split <;> norm_num
  · intro j
    simp [incidence_eq]
  · intro j e h
    rw [incidence_eq, if_neg]
    rintro rfl
    exact h ⟨hp.2.1 j, fun he => he.symm ▸ hp.1, fun he => he.symm ▸ hp.2.2.2⟩
  · intro j v
    simp only [incidence_eq, sum_ite_eq', mem_filter, mem_univ, true_and, hp.2.2.1 j]

theorem convex (F : Layered V G n) : Convex ℝ {z | F.UnitFlow z} := by
  rintro x (hx : F.UnitFlow x) y (hy : F.UnitFlow y) a b ha hb hab
  constructor
  · intro j e
    exact add_nonneg (mul_nonneg ha (hx.nonneg j e)) (mul_nonneg hb (hy.nonneg j e))
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hx.total, hy.total, mul_one, hab]
  · intro j e he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.support j e he,
      hy.support j e he, mul_zero, add_zero]
  · intro j v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hx.balance, hy.balance]

namespace UnitFlow

variable (h : F.UnitFlow z)
include h

theorem positive_path : ∃ p, F.Legal p ∧ ∀ j, 0 < z j (p j) := by
  classical
  have pos (j : Fin (n+1)) (s : Finset G) (hp : 0 < ∑ e ∈ s, z j e) :
      ∃ e ∈ s, 0 < z j e := by
    by_contra! h'
    exact hp.not_ge (sum_nonpos h')
  obtain ⟨e,_,he⟩ := pos 0 univ (by rw [h.total]; norm_num)
  let At (j : Fin (n+1)) := {e : G // 0 < z j e}
  have next (j : Fin n) (u : At j.castSucc) :
      ∃ v : At j.succ, F.dst u.val = F.src v.val := by
    have hh := h.balance j (F.dst u.val)
    obtain ⟨v,hv,hv'⟩ := pos _ _ (show 0 < ∑ v ∈ univ.filter
        (fun v => F.src v = F.dst u.val), z j.succ v from by
          rw [← hh]
          exact u.property.trans_le (single_le_sum (f := z j.castSucc)
            (fun v _ => h.nonneg _ v) (by simp)))
    exact ⟨⟨v,hv'⟩, (mem_filter.mp hv).2.symm⟩
  choose step hstep using next
  let p := Fin.induction (motive := At) ⟨e,he⟩ step
  have use (j) : F.Usable j (p j).val :=
    of_not_not fun h' => (p j).property.ne' (h.support j _ h')
  refine ⟨fun j => (p j).val, ⟨(use 0).2.1 rfl, fun j => (use j).1, ?_,
    (use _).2.2 rfl⟩, fun j => (p j).property⟩
  intro j
  dsimp only [p]
  rw [Fin.induction_succ]
  exact hstep j _

theorem peel {p : Fin (n+1) → G} (hp : F.Legal p) {a : ℝ} (ha : a < 1)
    (hmin : ∀ j, a ≤ z j (p j)) :
    F.UnitFlow (fun j e => (z j e - a * incidence p j e) / (1 - a)) := by
  classical
  have hc := unit_incidence hp
  have hb : 0 < 1 - a := sub_pos.mpr ha
  constructor
  · intro j e
    apply div_nonneg _ hb.le
    rw [incidence_eq]
    split
    · subst e
      rw [mul_one]
      exact sub_nonneg.mpr (hmin j)
    · rw [mul_zero, sub_zero]
      exact h.nonneg j e
  · intro j
    simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum, h.total, hc.total, mul_one, mul_inv_cancel₀ hb.ne']
  · intro j e he
    rw [h.support j e he, hc.support j e he, mul_zero, sub_zero, zero_div]
  · intro j v
    simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum, h.balance, hc.balance]

omit h in
def active (z : Marginal G n) : Finset (Fin (n+1) × G) :=
  univ.filter (fun t => 0 < z t.1 t.2)

theorem one_path {p : Fin (n+1) → G} (hp : F.Legal p) (hmin : ∀ j, 1 ≤ z j (p j)) :
    z = incidence p := by
  classical
  have hc := unit_incidence hp
  funext j
  have hn (e : G) (_ : e ∈ univ) : 0 ≤ z j e - incidence p j e := by
    rw [incidence_eq]
    split
    · subst e
      exact sub_nonneg.mpr (hmin j)
    · simpa using h.nonneg j e
  have he : ∑ e, (z j e - incidence p j e) = 0 := by
    rw [sum_sub_distrib, h.total, hc.total, sub_self]
  funext e
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp he e (mem_univ e))

theorem decomposition (path : X → Fin (n+1) → G)
    (legal : ∀ p, F.Legal p → ∃ x, path x = p) :
    z ∈ convexHull ℝ (Set.range fun x => incidence (path x)) := by
  classical
  suffices hh : ∀ k : ℕ, ∀ w, (active w).card = k → F.UnitFlow w →
      w ∈ convexHull ℝ (Set.range fun x => incidence (path x)) from hh _ z rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hw hf
    obtain ⟨p,hp,hpos⟩ := hf.positive_path
    have hm : incidence p ∈ convexHull ℝ (Set.range fun x => incidence (path x)) := by
      obtain ⟨x,hx⟩ := legal p hp
      exact subset_convexHull ℝ _ ⟨x,congrArg incidence hx⟩
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => w j (p j)) univ_nonempty
    let a := w j (p j)
    have hmin (i) : a ≤ w i (p i) := hj i (mem_univ i)
    rcases lt_or_ge a 1 with ha | ha
    · let u : Marginal G n := fun i e => (w i e - a * incidence p i e) / (1 - a)
      have hu := hf.peel hp ha hmin
      have ht : active u ⊂ active w := by
        constructor
        · intro y hy
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hnn := (unit_incidence hp).nonneg y.1 y.2
          have hz := (mem_filter.mp hy).2
          change 0 < (w y.1 y.2 - a * incidence p y.1 y.2) / (1 - a) at hz
          rw [lt_div_iff₀ (sub_pos.mpr ha), zero_mul] at hz
          exact (mul_nonneg (hpos j).le hnn).trans_lt (sub_pos.mp hz)
        · intro sub
          have hg := sub (show (j,p j) ∈ active w from mem_filter.mpr ⟨mem_univ _,hpos j⟩)
          have hh := (mem_filter.mp hg).2
          simp [u,incidence_eq,a] at hh
      have hc := ih _ ((card_lt_card ht).trans_eq hw) u rfl hu
      have he : a • incidence p + (1-a) • u = w := by
        funext i e
        change a * incidence p i e + (1-a) * ((w i e - a * incidence p i e) / (1 - a)) = _
        rw [mul_div_cancel₀ _ (sub_pos.mpr ha).ne', add_sub_cancel]
      exact he ▸ (convex_convexHull ℝ _) hm hc (show 0 ≤ a from (hpos j).le)
        (sub_nonneg.mpr ha.le) (by ring)
    · rwa [hf.one_path hp (fun i => ha.trans (hmin i))]

end UnitFlow

theorem unitFlow_eq (path : X → Fin (n+1) → G)
    (legal : ∀ p, F.Legal p ↔ ∃ x, path x = p) :
    {z | F.UnitFlow z} = convexHull ℝ (Set.range fun x => incidence (path x)) := by
  apply Set.Subset.antisymm
  · exact fun _ h => UnitFlow.decomposition h path fun p => (legal p).mp
  · apply convexHull_min _ (convex F)
    rintro _ ⟨x,rfl⟩
    exact unit_incidence ((legal _).mpr ⟨x,rfl⟩)

end
end IntervalSums.CutGraph.Layered
