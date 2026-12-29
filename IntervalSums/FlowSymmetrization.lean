/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowRenewal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Symmetrization with dependent records

The continuation is allowed to depend on the sampled records. Paired
swaps need preserve only the joint law of the records. The average over
signs uses every sign vector with equal probability.

An upper bound on the absolute Rademacher complexity is stated by testing
all selections of a function after the signs are revealed. For a finite
nonempty class this includes a maximizing selection.
-/

namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Law
variable {A B I : Type}

def uniform (A : Type) [Fintype A] : Law A :=
  ⟨A, inferInstance, fun _ => (Fintype.card A : ℝ)⁻¹, fun _ => by positivity, id⟩

theorem uniform_avg [Fintype A] (g : A → ℝ) :
    (uniform A).avg g = (Fintype.card A : ℝ)⁻¹ * ∑ a, g a := by
  simp only [uniform, avg, id_eq, mul_sum]

theorem uniform_normal (A : Type) [Fintype A] [Nonempty A] : (uniform A).Normal := by
  rw [Normal, uniform_avg, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

theorem avg_le_const (L : Law A) (hn : L.Normal) {f : A → ℝ} {c : ℝ}
    (h : ∀ a, f a ≤ c) : L.avg f ≤ c :=
  (L.avg_mono (g := fun _ => c) fun _ _ => h _).trans_eq (L.avg_const hn _)

theorem avg_comm (L : Law A) (R : Law B) (f : A → B → ℝ) :
    L.avg (fun x => R.avg (fun y => f x y)) = R.avg (fun y => L.avg (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_scale (L : Law A) (c : ℝ) (f : A → ℝ) :
    L.avg (fun x => c * f x) = c * L.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem uniform_perm [Fintype A] (e : Equiv.Perm A) (g : A → ℝ) :
    (uniform A).avg (fun i => g (e i)) = (uniform A).avg g := by
  rw [uniform_avg, uniform_avg, Equiv.sum_comp e g]

end Law

namespace Sample

variable {X G A I : Type} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then -1 else 1

def exchange (σ : I → Bool) (z : I → X × X) (i : I) : X × X :=
  if σ i then (z i).swap else z i

def signed (F : G → X → ℝ) (z : I → X) (σ : I → Bool) (g : G) : ℝ :=
  (Law.uniform I).avg fun i => sign (σ i) * F g (z i)

def Complexity (F : G → X → ℝ) (I : Type) [Fintype I] [DecidableEq I] (R : ℝ) : Prop :=
  ∀ (z : I → X) (choose : (I → Bool) → G),
    (Law.uniform (I → Bool)).avg (fun σ => |signed F z σ (choose σ)|) ≤ R

def gap (F : G → X → ℝ) (z : I → X × X) (g : G) : ℝ :=
  (Law.uniform I).avg (fun i => F g (z i).1) - (Law.uniform I).avg (fun i => F g (z i).2)

omit [DecidableEq I] in
theorem exchange_gap (F : G → X → ℝ) (z : I → X × X) (σ : I → Bool) (g : G) :
    gap F (exchange σ z) g =
      signed F (fun i => (z i).1) σ g - signed F (fun i => (z i).2) σ g := by
  rw [gap, signed, signed, ← Law.avg_sub, ← Law.avg_sub]
  apply Law.avg_congr
  intro i _
  change F g (exchange σ z i).1 - F g (exchange σ z i).2 = _
  simp only [exchange, sign, Law.uniform, id_eq]
  split_ifs <;> simp
  ring

def SwapInvariant (L : Law A) (z : A → I → X × X) : Prop :=
  ∀ (σ : I → Bool) (f : (I → X × X) → ℝ),
    L.avg (fun a => f (exchange σ (z a))) = L.avg (fun a => f (z a))

variable [Fintype G] [Nonempty G] {F : G → X → ℝ} {R : ℝ}

theorem symmetrize (hR : Complexity F I R) (L : Law A) (hn : L.Normal)
    (z : A → I → X × X) (hs : SwapInvariant L z) (choose : A → G) :
    L.avg (fun a => |gap F (z a) (choose a)|) ≤ 2 * R := by
  have hm (x : I → X × X) : ∃ g, ∀ h, |gap F x h| ≤ |gap F x g| := by
    obtain ⟨g, _, hg⟩ := exists_max_image univ (fun j => |gap F x j|) univ_nonempty
    exact ⟨g, fun h => hg h (mem_univ _)⟩
  choose best hb using hm
  let V := fun x => |gap F x (best x)|
  let P := Law.uniform (I → Bool)
  have he : L.avg (fun a => V (z a)) =
      L.avg (fun a => P.avg (fun σ => V (exchange σ (z a)))) := by
    rw [Law.avg_comm]
    simp only [hs _ V]
    exact (P.avg_const (Law.uniform_normal _) _).symm
  refine le_trans (L.avg_mono (g := fun a => V (z a)) fun _ _ => hb _ _) ?_
  rw [he]
  apply L.avg_le_const hn
  intro a
  let u := fun σ => best (exchange σ (z a))
  have hl := hR (fun i => (z a i).1) u
  have hr := hR (fun i => (z a i).2) u
  rw [two_mul]
  refine le_trans ?_ (add_le_add hl hr)
  rw [← Law.avg_add]
  apply P.avg_mono
  intro i _
  unfold V
  rw [exchange_gap]
  exact (abs_sub_le _ 0 _).trans (by simp [u])

end Sample

namespace Law
variable {X I : Type} [Fintype I] [DecidableEq I]

def iid (L : Law X) (I : Type) [Fintype I] [DecidableEq I] : Law (I → X) :=
  ⟨I → L.Ω, inferInstance, fun z => ∏ i, L.weight (z i),
    fun _ => prod_nonneg (fun _ _ => L.nonneg _), fun z i => L.draw (z i)⟩

theorem iid_normal (L : Law X) (hn : L.Normal) : (L.iid I).Normal := by
  simp only [Normal, avg, iid, mul_one] at *
  rw [← Fintype.prod_sum (κ := fun _ : I => L.Ω) (fun _ x => L.weight x)]
  simp [hn]

theorem iid_marginal (L : Law X) (hn : L.Normal) (i : I) (f : X → ℝ) :
    (L.iid I).avg (fun z => f (z i)) = L.avg f := by
  let g := fun j x => L.weight x * (if j = i then f (L.draw x) else 1)
  have he (j) : ∑ x, g j x = if j = i then L.avg f else 1 := by
    by_cases h : j = i
    · simp [g, h, avg]
    · simpa only [g, if_neg h, Normal, avg] using hn
  calc
    _ = ∑ z : I → L.Ω, ∏ j, g j (z j) := by
      simp only [iid, avg, g, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
    _ = ∏ j, ∑ x, g j x := (Fintype.prod_sum g).symm
    _ = _ := by simp [he]

theorem iid_mean [Nonempty I] (L : Law X) (hn : L.Normal) (f : X → ℝ) :
    (L.iid I).avg (fun z => (uniform I).avg (fun i => f (z i))) = L.avg f := by
  rw [avg_comm]
  simp only [L.iid_marginal hn]
  exact (uniform I).avg_const (uniform_normal _) _

end Law

namespace Sample
variable {X G A I : Type} [Fintype I] [DecidableEq I]

def pairLists (u v : I → X) : I → X × X := fun i => (u i, v i)

def swapLists (σ : I → Bool) (x : (I → X) × (I → X)) : (I → X) × (I → X) :=
  (fun i => if σ i then x.2 i else x.1 i, fun i => if σ i then x.1 i else x.2 i)

omit [Fintype I] [DecidableEq I] in
theorem swapLists_twice (σ : I → Bool) (x : (I → X) × (I → X)) :
    swapLists σ (swapLists σ x) = x := by
  ext i <;> simp only [swapLists] <;> split_ifs <;> rfl

theorem iid_swap (L : Law X) (σ : I → Bool) (f : (I → X × X) → ℝ) :
    (L.iid I).avg (fun u => (L.iid I).avg (fun v => f (exchange σ (pairLists u v)))) =
      (L.iid I).avg (fun u => (L.iid I).avg (fun v => f (pairLists u v))) := by
  let e : Equiv.Perm ((I → L.Ω) × (I → L.Ω)) :=
    ⟨swapLists σ, swapLists σ, swapLists_twice σ, swapLists_twice σ⟩
  let z := fun x : (I → L.Ω) × (I → L.Ω) => pairLists
    (fun i => L.draw (x.1 i)) (fun i => L.draw (x.2 i))
  have hz (x) : exchange σ (z x) = z (e x) := by
    funext i
    simp only [exchange, z, pairLists, e, Equiv.coe_fn_mk, swapLists]
    split_ifs <;> rfl
  have hw (x : (I → L.Ω) × (I → L.Ω)) :
      (∏ i, L.weight (x.1 i)) * ∏ i, L.weight (x.2 i) =
      (∏ i, L.weight ((e x).1 i)) * ∏ i, L.weight ((e x).2 i) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [e, Equiv.coe_fn_mk, swapLists]
    split_ifs <;> first | rfl | exact mul_comm _ _
  rw [← Law.pair_avg (L.iid I) (L.iid I) pairLists (fun x => f (exchange σ x)),
    ← Law.pair_avg (L.iid I) (L.iid I) pairLists f]
  exact Fintype.sum_equiv e _ _ fun x => congrArg₂ (· * ·) (hw x) (congrArg f (hz x))

variable [Fintype G] [Nonempty G] {F : G → X → ℝ} {R : ℝ}

/-- The list at a starting tuple has the product law of weighted records.
An independent second list is used only in the proof. -/
theorem start_estimate [Nonempty I] (hR : Complexity F I R)
    (L : Law A) (hn : L.Normal) (w : Law X) (hw : w.Normal) (z : A → I → X)
    (hz : ∀ f, L.avg (fun a => f (z a)) = (w.iid I).avg f) (choose : A → G) :
    L.avg (fun a => |(Law.uniform I).avg (fun i => F (choose a) (z a i)) -
      w.avg (F (choose a))|) ≤ 2 * R := by
  let P := w.iid I
  have hp : P.Normal := w.iid_normal hw
  let Q := L.pair P Prod.mk
  have hq : Q.Normal := by
    unfold Q
    rw [Law.Normal, Law.pair_avg, P.avg_const hp]
    exact hn
  let pairs := fun x : A × (I → X) => pairLists (z x.1) x.2
  have hi : SwapInvariant Q pairs := by
    intro σ f
    simp only [Q, Law.pair_avg, pairs]
    rw [hz (fun u => P.avg (fun v => f (exchange σ (pairLists u v)))),
      hz (fun u => P.avg (fun v => f (pairLists u v)))]
    exact iid_swap w σ f
  apply le_trans _ (symmetrize hR Q hq pairs hi (fun x => choose x.1))
  unfold Q
  rw [Law.pair_avg]
  apply L.avg_mono
  intro i _
  apply le_trans _ (P.abs_avg_le _)
  simp only [pairs, gap, pairLists, Law.avg_sub, P.avg_const hp]
  rw [w.iid_mean hw]

end Sample
end
end IntervalSums.Flow
