/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointSampling
public import IntervalSums.Ordinary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realizing signed combinations of tree counts

A signed combination of normalized laws preserves balance and total
root mass. If roots cannot occur as children, nonnegative tuple totals
also imply nonnegative root masses. This holds for the ordinary rank
grammar and for every enlargement projecting to it.

The resulting sampler simultaneously recovers every additive tuple
test. Its local laws over a projection are unnormalized restrictions
of the very same tuple masses, including on fibres of mass zero.
-/
namespace IntervalSums.Flow.System
open Finset
noncomputable section

variable {S T U V Ω : Type} {H : System S T} {G : System U V}

/-- A root state has no incoming child port. -/
def RootsSeparate (H : System S T) : Prop :=
  ∀ t s, H.root s → ¬ (H.kids t).Has s

theorem Projection.rootsSeparate (q : Projection H G) (hg : G.RootsSeparate) :
    H.RootsSeparate := by
  intro t s hs ht
  apply hg (q.tuple t) (q.state s) (q.root s hs)
  rw [q.kids]
  cases he : H.kids t <;> simp only [he,Branch.map,Branch.Has] at ht ⊢
  · exact congrArg q.state ht
  · exact ht.imp (congrArg q.state) (congrArg q.state)

theorem ordinary_rootsSeparate {n : ℕ} {A I Z : Type} (P : Instance n A S I Z)
    (X : Fin n → A → ℕ) (δ : ℝ) (h d : ℕ) :
    (Ordinary.grammar P X δ h d).RootsSeparate := by
  intro t s hs ht
  have he := Ordinary.down t s ht
  have hl : (Ordinary.src t).level.val ≤ h+1 := Nat.le_of_lt_succ (Ordinary.src t).level.isLt
  have hm := Nat.mul_le_mul_right (n+1) hl
  rw [Ordinary.State.order,Ordinary.State.order,hs.1,hs.2.1,hs.2.2.1] at he
  simp only [Fin.val_last,Fin.val_zero,Nat.sub_zero] at he
  omega

variable [Fintype Ω] (p : Ω → ℝ) (L : Ω → Law (Tree T))

def signedTuples [DecidableEq T] (t : T) : ℝ :=
  ∑ j, p j * (L j).avg (fun x => x.count t)

def signedRoots (H : System S T) [DecidableEq S] (s : S) : ℝ :=
  ∑ j, p j * (L j).avg (fun x => if H.src x.top = s then 1 else 0)

theorem signed_total [Fintype T] [DecidableEq T] (f : T → ℝ) :
    ∑ t, signedTuples p L t * f t = ∑ j, p j * (L j).avg (Tree.total f) := by
  simp only [signedTuples,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  congr 1
  simp only [Law.avg,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,Tree.reconstruct]

theorem signed_root_test (H : System S T) [Fintype S] [DecidableEq S] (g : S → ℝ) :
    ∑ s, H.signedRoots p L s * g s =
      ∑ j, p j * (L j).avg (fun x => g (H.src x.top)) := by
  simp only [signedRoots,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  congr 1
  simp only [Law.avg,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [ite_mul]

variable [DecidableEq S]

theorem signed_root_zero (hs : ∀ j, (L j).Supports H.Accepted)
    {s : S} (h : ¬ H.root s) : H.signedRoots p L s = 0 := by
  apply sum_eq_zero
  intro j _
  rw [(L j).avg_congr (g := fun _ => 0) (fun i hi =>
    if_neg (fun e : H.src ((L j).draw i).top = s => h (e ▸ (hs j i hi).1)))]
  simp [Law.avg]

variable [Fintype S] [Fintype T] [DecidableEq T]

theorem signed_balance (hs : ∀ j, (L j).Supports H.Accepted) (g : S → ℝ) :
    ∑ t, signedTuples p L t * (g (H.src t) - (H.kids t).sum g) =
      ∑ s, H.signedRoots p L s * g s := by
  rw [signed_total,signed_root_test]
  exact sum_congr rfl fun j _ => congrArg (p j * ·)
    ((L j).avg_congr fun i hi => (hs j i hi).2.telescopes g)

theorem signed_root_nonneg (hr : H.RootsSeparate)
    (hs : ∀ j, (L j).Supports H.Accepted) (ht : ∀ t, 0 ≤ signedTuples p L t) :
    ∀ s, 0 ≤ H.signedRoots p L s := by
  intro s
  by_cases h : H.root s
  · have hz (t : T) : (H.kids t).sum (fun y => if y = s then 1 else 0) = 0 := by
      have hh := hr t s h
      cases he : H.kids t <;> simp only [he,Branch.Has,not_or] at hh
      · rfl
      · exact if_neg hh
      · rw [Branch.sum,if_neg hh.1,if_neg hh.2,add_zero]
    have hb := signed_balance p L hs (fun y => if y = s then 1 else 0)
    simp only [hz,sub_zero,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true] at hb
    rw [← hb]
    exact sum_nonneg fun t _ => ite_nonneg (ht _) le_rfl
  exact (signed_root_zero p L hs h).symm.le

/-- For unrestricted systems a state may be both a root and a child.
In this case root nonnegativity is a separate linear condition. -/
theorem signed_feasible (hp : ∑ j, p j = 1) (hn : ∀ j, (L j).Normal)
    (hs : ∀ j, (L j).Supports H.Accepted) (ht : ∀ t, 0 ≤ signedTuples p L t)
    (hr : ∀ s, 0 ≤ H.signedRoots p L s) :
    H.Feasible (H.signedRoots p L) (signedTuples p L) := by
  apply feasible_of_test ht hr
  · intro s h
    exact of_not_not fun h' => h.ne' (signed_root_zero p L hs h')
  · have he := signed_root_test p L H (fun _ => 1)
    simpa only [mul_one,show ∀ j, (L j).avg (fun _ => 1) = 1 from hn,hp] using he
  · exact signed_balance p L hs

theorem signed_feasible_of_separate (hr : H.RootsSeparate) (hp : ∑ j, p j = 1)
    (hn : ∀ j, (L j).Normal) (hs : ∀ j, (L j).Supports H.Accepted)
    (ht : ∀ t, 0 ≤ signedTuples p L t) :
    H.Feasible (H.signedRoots p L) (signedTuples p L) :=
  signed_feasible p L hp hn hs ht (signed_root_nonneg p L hr hs ht)

/-- For an arbitrary system the two nonnegativity tests are also
necessary. In particular root counts are determined by additive tests
through telescoping, even if a root is reachable from a higher state. -/
theorem signed_sample_iff (hp : ∑ j, p j = 1) (hn : ∀ j, (L j).Normal)
    (hs : ∀ j, (L j).Supports H.Accepted) :
    (∃ K : Law (Tree T), K.Normal ∧ K.Supports H.Accepted ∧
      ∀ f, K.avg (Tree.total f) = ∑ j, p j * (L j).avg (Tree.total f)) ↔
    (∀ t, 0 ≤ signedTuples p L t) ∧ (∀ s, 0 ≤ H.signedRoots p L s) := by
  constructor
  · rintro ⟨K,hK,hA,hf⟩
    have ht (f : T → ℝ) : K.avg (Tree.total f) = ∑ t, signedTuples p L t * f t :=
      (hf f).trans (signed_total p L f).symm
    have hr : H.Realizes K (H.signedRoots p L) (signedTuples p L) := by
      refine ⟨hK,hA,fun g => ?_,ht⟩
      rw [← signed_balance p L hs,← ht]
      exact K.avg_congr fun i hi => ((hA i hi).2.telescopes g).symm
    exact ⟨hr.feasible.nonneg,hr.feasible.root_nonneg⟩
  · rintro ⟨ht,hr⟩
    have h := signed_feasible p L hp hn hs ht hr
    exact ⟨h.law,h.normal,h.supports,fun f => (h.avg_total f).trans (signed_total p L f)⟩

/-- A single genuine tree law for every additive test and every root test. -/
theorem signed_sample (hr : H.RootsSeparate) (hp : ∑ j, p j = 1)
    (hn : ∀ j, (L j).Normal) (hs : ∀ j, (L j).Supports H.Accepted)
    (ht : ∀ t, 0 ≤ signedTuples p L t) :
    ∃ K : Law (Tree T), K.Normal ∧ K.Supports H.Accepted ∧
      (∀ f, K.avg (Tree.total f) = ∑ j, p j * (L j).avg (Tree.total f)) ∧
      ∀ g : S → ℝ, K.avg (fun x => g (H.src x.top)) =
        ∑ j, p j * (L j).avg (fun x => g (H.src x.top)) := by
  have h := signed_feasible_of_separate p L hr hp hn hs ht
  exact ⟨h.law,h.normal,h.supports,fun f => (h.avg_total f).trans (signed_total p L f),
    fun g => (h.root_avg g).trans (signed_root_test p L H g)⟩

section Projected

variable [Fintype V] [DecidableEq V] (q : Projection H G)

omit [Fintype S] [DecidableEq S] [Fintype V] in
theorem signed_push :
    push q.tuple (signedTuples p L) =
      signedTuples p (fun j => (L j).map (Tree.map q.tuple)) := by
  funext v
  have he := signed_total p L (fun t => if q.tuple t = v then 1 else 0)
  simpa only [push,signedTuples,Tree.count,Law.map_avg,Tree.map_total,
    mul_ite,mul_one,mul_zero,← sum_filter] using he

variable {ρ : S → ℝ} {a : T → ℝ}

/-- The disintegration uses the original masses, including on zero
fibres. All address factors are one since the port sums already
include the address probabilities. -/
def Feasible.jointSampling (h : H.Feasible ρ a) : JointSampling q (push q.tuple a) where
  draw v := ⟨{t // q.tuple t = v},inferInstance,fun t => a t.val,
    fun t => h.nonneg t.val,Subtype.val⟩
  total v := by
    simp only [Law.avg,mul_one]
    exact (sum_subtype _ (p := fun t => q.tuple t = v) (fun t => by simp) a).symm
  over _ t _ := t.property
  initial := ρ
  initial_nonneg := h.root_nonneg
  initial_support := h.root_support
  initial_total := h.root_total
  address _ := 1
  labels i s := ∑ t with H.port t i = some s, a t
  rootLabels := ρ
  root_eq _ := (one_mul _).symm
  deletion i s := by
    rw [one_mul]
    refine (Fintype.sum_fiberwise q.tuple (fun t =>
      a t * (if H.port t i = some s then 1 else 0))).trans ?_
    simp only [mul_ite,mul_zero,mul_one,sum_filter]
  agree s := by
    have he : (∑ t with H.port t .source = some s, a t) = H.mass a s :=
      sum_subtype _ (p := fun t => H.src t = s) (fun t => by simp [port]) a
    rw [he,h.balance,sum_filter,sum_filter,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    cases hk : H.kids t <;> simp [port,hk,Branch.multiplicity,Branch.sum,mul_add,mul_ite]

theorem Feasible.jointSampling_weight (h : H.Feasible ρ a) :
    (h.jointSampling q).weight = a := by
  funext t
  refine (Fintype.sum_fiberwise q.tuple (fun u => a u * (if u = t then 1 else 0))).trans ?_
  simp [mul_ite]

/-- Every local draw above a base tuple gives the signed total of the
corresponding occurrence test. The entire joint tuple may be observed. -/
theorem signed_joint (hr : G.RootsSeparate) (hp : ∑ j, p j = 1)
    (hn : ∀ j, (L j).Normal) (hs : ∀ j, (L j).Supports H.Accepted)
    (ht : ∀ t, 0 ≤ signedTuples p L t) :
    ∃ d : JointSampling q (push q.tuple (signedTuples p L)),
      d.initial = H.signedRoots p L ∧ d.weight = signedTuples p L ∧
      ∀ v f, (d.draw v).avg f = ∑ j, p j * (L j).avg
        (Tree.total (fun t => if q.tuple t = v then f t else 0)) := by
  have h := signed_feasible_of_separate p L (q.rootsSeparate hr) hp hn hs ht
  refine ⟨h.jointSampling q,rfl,h.jointSampling_weight q,fun v f => ?_⟩
  rw [← JointSampling.local_test,h.jointSampling_weight,← signed_total,sum_filter]
  simp only [mul_ite,mul_zero]

end Projected
end
end IntervalSums.Flow.System
