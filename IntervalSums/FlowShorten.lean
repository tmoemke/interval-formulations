/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSymmetrization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Discarding slots from an exchangeable list

A uniform injection chooses an ordered sample without replacement.
Its empirical mean is unbiased. Shortening both groups to the smaller
size and exchanging matched pairs gives the local discard estimate.
No independence assumption on the labels is used.
-/

namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Law
variable {I B : Type} [Fintype I] [Fintype B] [Nonempty (I ↪ B)]

theorem embedding_marginal (i : I) (f : B → ℝ) :
    (uniform (I ↪ B)).avg (fun e => f (e i)) = (uniform B).avg f := by
  classical
  let L := uniform (I ↪ B)
  let m := fun b => L.avg (fun e => if e i = b then 1 else 0)
  have he (b c : B) : m b = m c := by
    let τ := Equiv.swap b c
    let P := Equiv.embeddingCongr (Equiv.refl I) τ
    unfold m L
    rw [← uniform_perm P]
    refine avg_congr _ fun e _ => ?_
    change I ↪ B at e
    change (if τ (e i) = b then (1 : ℝ) else 0) = (if e i = c then 1 else 0)
    rw [τ.apply_eq_iff_eq_symm_apply]
    simp [τ]
  have hsum : ∑ b, m b = 1 := by
    unfold m
    rw [← avg_sum]
    simpa using (L.avg_const (uniform_normal _) 1)
  have hm (b : B) : m b = (Fintype.card B : ℝ)⁻¹ := by
    have hh : ∑ _ : B, m b = 1 := (sum_congr rfl fun c _ => he b c).trans hsum
    rw [sum_const, nsmul_eq_mul, card_univ] at hh
    exact (inv_eq_of_mul_eq_one_right hh).symm
  have ht : L.avg (fun e => f (e i)) = ∑ b, m b * f b := by
    simp only [m, avg, sum_mul, mul_assoc]
    rw [sum_comm (s := (univ : Finset B))]
    simp [ite_mul]
  rw [ht, uniform_avg]
  simp only [hm, mul_sum]

theorem embedding_mean [Nonempty I] (f : B → ℝ) :
    (uniform (I ↪ B)).avg (fun e => (uniform I).avg (fun i => f (e i))) =
      (uniform B).avg f := by
  rw [avg_comm]
  simp only [embedding_marginal]
  exact (uniform I).avg_const (uniform_normal _) _

end Law

namespace Sample
variable {X G A I B C J : Type}

def Exchangeable (L : Law A) (z : A → J → X) : Prop :=
  ∀ (τ : Equiv.Perm J) (f : (J → X) → ℝ),
    L.avg (fun a => f (fun j => z a (τ j))) = L.avg (fun a => f (z a))

def matched (e : I ↪ B) (d : I ↪ C) (x : B ⊕ C → X) : I → X × X :=
  fun i => (x (.inl (e i)), x (.inr (d i)))

def flip (σ : I → Bool) : I ⊕ I → I ⊕ I
  | .inl i => if σ i then .inr i else .inl i
  | .inr i => if σ i then .inl i else .inr i

theorem flip_involutive (σ : I → Bool) : Function.Involutive (flip σ) := by
  intro t
  cases t with
  | inl i => cases h : σ i <;> simp [flip, h]
  | inr i => cases h : σ i <;> simp [flip, h]

theorem Exchangeable.swap {L : Law A} {z : A → B ⊕ C → X} (h : Exchangeable L z)
    (e : I ↪ B) (d : I ↪ C) : SwapInvariant L (fun a => matched e d (z a)) := by
  classical
  intro σ f
  let j := e.sumMap d
  let q := Equiv.ofInjective j j.injective
  let π : Equiv.Perm (I ⊕ I) := ⟨flip σ, flip σ, flip_involutive σ, flip_involutive σ⟩
  let τ := π.extendDomain q
  have ht (t : I ⊕ I) : τ (j t) = j (flip σ t) :=
    Equiv.Perm.extendDomain_apply_image π q t
  have he (x : B ⊕ C → X) : exchange σ (matched e d x) = matched e d (fun b => x (τ b)) := by
    funext i
    change (if σ i then (x (j (.inr i)), x (j (.inl i))) else (x (j (.inl i)), x (j (.inr i)))) =
      (x (τ (j (.inl i))), x (τ (j (.inr i))))
    rw [ht, ht]
    cases hs : σ i <;> simp [flip, hs]
  simp only [he]
  exact h τ (fun x => f (matched e d x))

variable [Fintype I] [Nonempty I] [Fintype B] [Fintype C]
  [Nonempty (I ↪ B)] [Nonempty (I ↪ C)]

def difference (F : G → X → ℝ) (x : B ⊕ C → X) (g : G) : ℝ :=
  (Law.uniform B).avg (fun b => F g (x (.inl b))) -
    (Law.uniform C).avg (fun c => F g (x (.inr c)))

theorem shorten (F : G → X → ℝ) (x : B ⊕ C → X) (g : G) :
    (Law.uniform (I ↪ B)).avg (fun e => (Law.uniform (I ↪ C)).avg
      (fun d => gap F (matched e d x) g)) = difference F x g := by
  simp only [gap, matched, Law.avg_sub, Law.avg_const _ (Law.uniform_normal _)]
  rw [Law.embedding_mean (fun b => F g (x (.inl b))),
    Law.embedding_mean (fun c => F g (x (.inr c)))]
  rfl

variable [DecidableEq I] [Fintype G] [Nonempty G] {F : G → X → ℝ} {R : ℝ}

theorem difference_bound (hR : Complexity F I R) (L : Law A) (hn : L.Normal)
    (z : A → B ⊕ C → X) (hs : Exchangeable L z) (choose : A → G) :
    L.avg (fun a => |difference F (z a) (choose a)|) ≤ 2 * R := by
  let P := Law.uniform (I ↪ B)
  let Q := Law.uniform (I ↪ C)
  let V := fun a (e : I ↪ B) (d : I ↪ C) => gap F (matched e d (z a)) (choose a)
  have hp : L.avg (fun a => |difference F (z a) (choose a)|) ≤
      L.avg (fun a => P.avg (fun e => Q.avg (fun d => |V a e d|))) := by
    apply L.avg_mono
    intro i _
    rw [← shorten (I := I)]
    exact (P.abs_avg_le _).trans (P.avg_mono fun j _ => Q.abs_avg_le _)
  apply hp.trans
  rw [Law.avg_comm]
  apply P.avg_le_const (Law.uniform_normal _)
  intro e
  rw [Law.avg_comm]
  apply Q.avg_le_const (Law.uniform_normal _)
  intro d
  exact symmetrize hR L hn _ (hs.swap e d) choose

omit [Fintype I] [Nonempty I] [Nonempty (I ↪ B)] [Nonempty (I ↪ C)]
    [DecidableEq I] [Fintype G] [Nonempty G] in
theorem split_mean [Nonempty B] [Nonempty C] (f : B ⊕ C → ℝ) :
    (Law.uniform B).avg (fun b => f (.inl b)) - (Law.uniform (B ⊕ C)).avg f =
      (1 - (Fintype.card B : ℝ) / Fintype.card (B ⊕ C)) *
        ((Law.uniform B).avg (fun b => f (.inl b)) - (Law.uniform C).avg (fun c => f (.inr c))) := by
  have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  simp only [Law.uniform_avg, Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type]
  field_simp
  ring

/-- Take the retained positions in B, discarded positions in C and
an index type I of size at most each group, usually their minimum. -/
theorem discard_estimate [Nonempty B] [Nonempty C] (hR : Complexity F I R)
    (L : Law A) (hn : L.Normal) (z : A → B ⊕ C → X) (hs : Exchangeable L z)
    (choose : A → G) :
    L.avg (fun a =>
      |(Law.uniform B).avg (fun b => F (choose a) (z a (.inl b))) -
        (Law.uniform (B ⊕ C)).avg (fun j => F (choose a) (z a j))|) ≤
      2 * (1 - (Fintype.card B : ℝ) / Fintype.card (B ⊕ C)) * R := by
  have hk : (0 : ℝ) < Fintype.card (B ⊕ C) := by exact_mod_cast Fintype.card_pos
  have hw : 0 ≤ 1 - (Fintype.card B : ℝ) / Fintype.card (B ⊕ C) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hk, one_mul, Fintype.card_sum, Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  have he (a) := split_mean (B := B) (C := C) (fun j => F (choose a) (z a j))
  simp only [he, abs_mul, abs_of_nonneg hw, Law.avg_scale]
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (difference_bound hR L hn z hs choose) hw

end Sample
end
end IntervalSums.Flow
