/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Flow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An integral circulation for each outcome

A bounded real circulation on finitely many arcs of integral capacity is
the expectation of integral circulations. Balance is tested against all
vertex potentials. To find a perturbation, remove a nonintegral arc and
look at vertices that can be joined to its tail using interior arcs.
If its head were unreachable the corresponding cut would express the
nonintegral flow as a signed sum of integral capacities.

This avoids any reliance on a linear programming or integrality oracle.
-/

namespace IntervalSums.Service.Circulation
open Finset Flow
noncomputable section

variable {E V : Type} [Fintype E]

/-- Zero net flux for every vertex potential. -/
def Balanced (a b : E → V) (x : E → ℝ) : Prop :=
  ∀ g : V → ℝ, ∑ i, x i * (g (b i) - g (a i)) = 0

def Bounded (c : E → ℕ) (x : E → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ c i

def interior (c : E → ℕ) (x : E → ℝ) : Finset E :=
  univ.filter (fun i => 0 < x i ∧ x i < c i)

variable {a b : E → V} {c : E → ℕ} {x : E → ℝ}

@[simp] theorem mem_interior {i : E} : i ∈ interior c x ↔ 0 < x i ∧ x i < c i := by
  simp [interior]

theorem fixedValue (hx : Bounded c x) {i : E} (hi : i ∉ interior c x) :
    x i = 0 ∨ x i = c i := by
  by_cases h : x i = 0
  · exact Or.inl h
  right
  exact ((hx i).2.eq_or_lt.resolve_right fun h' =>
    hi (mem_interior.mpr ⟨lt_of_le_of_ne (hx i).1 (Ne.symm h), h'⟩))

private def Reach (a b : E → V) (s : Finset E) (u v : V) : Prop :=
  ∃ d : E → ℝ, (∀ i, i ∉ s → d i = 0) ∧
    ∀ g : V → ℝ, ∑ i, d i * (g (b i) - g (a i)) = g v - g u

private theorem reach_refl {s : Finset E} {u : V} : Reach a b s u u := by
  exact ⟨fun _ => 0, fun _ _ => rfl, fun g => by simp⟩

private theorem reach_edge {s : Finset E} {i : E} (hi : i ∈ s) :
    Reach a b s (a i) (b i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j hj
    exact if_neg (by rintro rfl; exact hj hi)
  · intro g
    simp [ite_mul]

private theorem Reach.rev {s : Finset E} {u v : V} (h : Reach a b s u v) :
    Reach a b s v u := by
  obtain ⟨d,hd,hg⟩ := h
  refine ⟨fun i => -d i, fun i hi => by simp [hd i hi], ?_⟩
  intro g
  simp only [neg_mul, sum_neg_distrib, hg, neg_sub]

private theorem Reach.trans {s : Finset E} {u v w : V}
    (h : Reach a b s u v) (k : Reach a b s v w) : Reach a b s u w := by
  obtain ⟨d,hd,hg⟩ := h
  obtain ⟨f,hf,hg'⟩ := k
  refine ⟨fun i => d i + f i, fun i hi => by simp [hd i hi,hf i hi], ?_⟩
  intro g
  simp only [add_mul,sum_add_distrib,hg,hg']
  ring

/-- On a cut separating the endpoints of e, if every other interior
arc stays on one side, then the flow on e is integral. -/
private theorem integral_of_cut (hx : Bounded c x) (hb : Balanced a b x)
    (e : E) (g : V → ℤ) (hg : g (b e) - g (a e) = -1)
    (hc : ∀ i, i ≠ e → i ∈ interior c x → g (b i) = g (a i)) :
    ∃ k : ℤ, x e = k := by
  classical
  let w : E → ℤ := fun i => if i = e ∨ x i = 0 then 0 else c i
  refine ⟨∑ i, w i * (g (b i) - g (a i)), ?_⟩
  have term (i : E) :
      x i * ((g (b i) : ℝ) - g (a i)) =
      (w i : ℝ) * ((g (b i) : ℝ) - g (a i)) - (if i = e then x e else 0) := by
    by_cases hie : i = e
    · subst i
      rw [← Int.cast_sub,hg]
      simp [w]
    rw [if_neg hie,sub_zero]
    by_cases hi : i ∈ interior c x
    · simp [hc i hie hi]
    rcases fixedValue hx hi with h|h
    · simp [w,h]
    by_cases hz : x i = 0
    · simp [w,hz]
    simp [w,hie,hz]
    exact Or.inl h
  have H := hb (fun v => (g v : ℝ))
  simp only [term,sum_sub_distrib] at H
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub]
  simpa using (sub_eq_zero.mp H).symm

/-- A nonintegral arc admits a nonzero circulation supported on the
strictly interior arcs. The perturbation has coefficient -1 on e. -/
theorem direction (hx : Bounded c x) (hb : Balanced a b x)
    {e : E} (he : ¬∃ k : ℤ, x e = k) :
    ∃ d : E → ℝ, Balanced a b d ∧ (∀ i, i ∉ interior c x → d i = 0) ∧ d e = -1 := by
  classical
  have hei : e ∈ interior c x := by
    by_contra hn
    rcases fixedValue hx hn with h|h
    · exact he ⟨0, by simpa using h⟩
    · exact he ⟨c e, by simpa using h⟩
  let s := (interior c x).erase e
  have hr : Reach a b s (a e) (b e) := by
    by_contra hn
    let g : V → ℤ := fun v => if Reach a b s (a e) v then 1 else 0
    apply he
    refine integral_of_cut hx hb e g ?_ ?_
    · simp [g,hn,reach_refl]
    intro i hi hin
    have hu : Reach a b s (a i) (b i) := reach_edge (mem_erase.mpr ⟨hi,hin⟩)
    have iff : Reach a b s (a e) (b i) ↔ Reach a b s (a e) (a i) :=
      ⟨fun h => h.trans hu.rev, fun h => h.trans hu⟩
    simp only [g,iff]
  obtain ⟨f,hf,hg⟩ := hr
  refine ⟨fun i => f i - if i = e then 1 else 0, ?_, ?_, ?_⟩
  · intro g
    simp [sub_mul, sum_sub_distrib, ite_mul, hg]
  · intro i hi
    have hne : i ≠ e := by rintro rfl; exact hi hei
    have hh : i ∉ s := fun hs => hi (mem_of_mem_erase hs)
    simp [hf i hh,hne]
  · simp [hf e (by simp [s])]

end
end IntervalSums.Service.Circulation
