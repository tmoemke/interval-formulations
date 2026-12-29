/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Ordinary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local semantics of an ordinary state

A segment contains its endpoint cuts, and the letters between them.
A split allocates its separating arc to the parent. Arbitrary letter
costs add exactly, including for a one-cut segment.
-/
namespace IntervalSums.Ordinary
open Truncation
noncomputable section

variable {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}

def segment (x : Word n A) (f : Fin n → A → ℝ) (l u : ℕ) :=
  ∑ i : Fin n, if l ≤ i.val ∧ i.val < u then f i (x i) else 0

@[simp] theorem segment_empty (x : Word n A) (f : Fin n → A → ℝ) (l : ℕ) :
    segment x f l l = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (by omega)

@[simp] theorem segment_full (x : Word n A) (f : Fin n → A → ℝ) :
    segment x f 0 n = ∑ i, f i (x i) := by
  exact Finset.sum_congr rfl fun i _ => if_pos ⟨Nat.zero_le _,i.isLt⟩

theorem segment_split (x : Word n A) (f : Fin n → A → ℝ) (i : Fin n) {l u : ℕ}
    (hl : l ≤ i.val) (hu : i.val < u) :
    segment x f l u = f i (x i) + (segment x f l i.val + segment x f (i.val+1) u) := by
  have he : f i (x i) = ∑ j : Fin n, if j = i then f j (x j) else 0 := by simp
  rw [he, segment, segment, segment, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp [hl,hu]
  rw [if_neg hj,zero_add]
  by_cases h : j.val < i.val
  · simp [show ¬i.val+1 ≤ j.val by omega,h,show j.val < u by omega]
  · have hg : i.val+1 ≤ j.val := by omega
    simp [h,hg,show l ≤ j.val by omega]

theorem segment_congr {x y : Word n A} (f : Fin n → A → ℝ) {l u : ℕ}
    (hx : ∀ i : Fin n, l ≤ i.val → i.val < u → x i = y i) :
    segment x f l u = segment y f l u := by
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i h
    rw [hx i h.1 h.2]
  · rfl

theorem checks_congr {T : Marks.Tree} {h l u : ℕ} {x y : Word n A}
    (hs : T.Shape h l u)
    (hc : Checks D δ (steps X x) T h l u)
    (he : ∀ i : Fin n, l ≤ i.val → i.val+1 < u → x i = y i) :
    Checks D δ (steps X y) T h l u := by
  have he' (i : ℕ) (hl : l ≤ i) (hu : i+1 < u) : steps X x i = steps X y i := by
    unfold steps
    split
    · rename_i hi
      rw [he ⟨i,hi⟩ hl hu]
    · rfl
  clear he
  induction T generalizing h l u with
  | gap => simp [Checks]
  | leaf =>
    cases h with
    | succ h => simp [Checks] at hc
    | zero =>
      rw [Checks] at hc ⊢
      exact fun i hl hu => (he' i hl hu).symm.trans (hc i hl hu)
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Checks] at hc
    | succ h =>
      rw [Checks] at hc ⊢
      rw [Marks.Tree.Shape] at hs
      obtain ⟨_,hl,hu,hL,hR⟩ := hs
      refine ⟨ihL hL hc.1 (fun i a b => he' i a (by omega)),
        ihR hR hc.2.1 (fun i a b => he' i (by omega) b), ?_⟩
      intro hj hk
      rw [← he' _ (by omega) (by omega)]
      exact hc.2.2 hj hk

abbrev Payment (n : ℕ) (A : Type) := (Fin n → A → ℝ) → ℝ

structure View (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (s : State n H D S) (T : Marks.Tree) (c : Payment n A) (x : Word n A)
    (π : Fin (n+1) → S) : Prop where
  ordered : s.lo.val ≤ s.hi.val
  shape : T.Shape s.level.val s.lo.val (s.hi.val+1)
  checks : Checks D δ (steps X x) T s.level.val s.lo.val (s.hi.val+1)
  gaps : s.boundary = distances D T s.level.val s.lo.val (s.hi.val+1)
  first : π s.lo = s.first
  last : π s.hi = s.last
  arcs : ∀ i : Fin n, s.lo.val ≤ i.val → i.val < s.hi.val →
    P.transition i (π i.castSucc) (x i) (π i.succ)
  cost : ∀ f, c f = segment x f s.lo.val s.hi.val

def Reads (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (s : State n H D S) (T : Marks.Tree) (c : Payment n A) :=
  ∃ x π, View P X δ s T c x π

namespace Reads
variable {s v u : State n H D S} {T R : Marks.Tree} {c d : Payment n A}

theorem stop (x : Word n A) (h : s.level.val = 0) (eq : s.lo = s.hi)
    (same : s.first = s.last) (g : s.boundary = (0,0)) :
    Reads P X δ s .leaf (fun _ => 0) := by
  refine ⟨x, fun _ => s.first, by rw [eq], ?_, ?_, ?_, rfl, same, ?_, ?_⟩
  · simp [h,eq,Marks.Tree.Shape]
  · rw [h, Checks, eq]
    intro i hi hu
    omega
  · simpa only [h,distances] using g
  · rw [eq]
    intro i hi hu
    omega
  · simp [eq]

theorem step (hchild : Reads P X δ v T c)
    (i : Fin n) (a : A) (h : s.level.val = 0)
    (low : s.lo = i.castSucc) (inside : i.val < s.hi.val)
    (g : s.boundary = (0,0))
    (hv : v.level.val = 0) (l : v.lo = i.succ) (u : v.hi = s.hi) (r : v.last = s.last)
    (arc : P.transition i s.first a v.first) (zero : X i a = 0) :
    Reads P X δ s .leaf (fun f => f i a + c f) := by
  obtain ⟨x,π,hx⟩ := hchild
  let y := fun j : Fin n => if j = i then a else x j
  let q := fun j : Fin (n+1) => if j = i.castSucc then s.first else π j
  have ht : T = .leaf := by
    have hs := hx.shape
    rw [hv,l,u] at hs
    cases T <;> simp [Marks.Tree.Shape] at hs ⊢
    omega
  subst T
  have he (j : Fin n) (hj : i.val+1 ≤ j.val) : y j = x j := if_neg (by omega)
  have hq (j : Fin (n+1)) (hj : i.val+1 ≤ j.val) : q j = π j := if_neg (show j ≠ i.castSucc by rintro rfl; simp at hj)
  have hl : s.lo.val = i.val := by rw [low]; rfl
  refine ⟨y,q,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h,Marks.Tree.Shape]
    omega
  · rw [h,Checks]
    intro j hj hju
    by_cases hj' : j = i.val
    · subst j
      rw [steps_at]
      simpa [y] using zero
    have hc := hx.checks
    rw [hv, Checks,l,u] at hc
    have hjn : j < n := by omega
    let b : Fin n := ⟨j,hjn⟩
    have hb := hc j (by simp; omega) hju
    change steps X x b.val = 0 at hb
    change steps X y b.val = 0
    rw [steps_at,he b (by change i.val+1 ≤ j; omega)]
    exact (steps_at b x).symm.trans hb
  · simpa only [h,distances] using g
  · simp [q,low]
  · rw [hq _ inside, ← u, hx.last, r]
  · intro j hj hu
    by_cases hij : j = i
    · subst j
      rw [hq i.succ (by simp), ← l, hx.first]
      simpa [q,y] using arc
    rw [he j (by omega), hq _ (by simp; omega), hq _ (by simp; omega)]
    exact hx.arcs j (by rw [l]; simp; omega) (by rwa [u])
  · intro f
    rw [segment_split y f i (by omega) inside,hl,segment_empty,zero_add,hx.cost,l,u]
    simp only [Fin.val_succ]
    rw [segment_congr (x := y) (y := x) (l := i.val+1) f (fun j hj _ => he j hj)]
    simp [y]

theorem left (hchild : Reads P X δ v T c) (h : s.level.val = v.level.val + 1)
    (l : v.lo = s.lo) (u : v.hi = s.hi) (f : v.first = s.first) (r : v.last = s.last)
    (g : s.boundary = (v.left.val, tau D (2^v.level.val + v.right.val))) :
    Reads P X δ s (.node (s.hi.val+1) T .gap) c := by
  obtain ⟨x,π,hx⟩ := hchild
  have hn := hx.ordered
  refine ⟨x,π,by rwa [← l,← u],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h,← l,← u,Marks.Tree.Shape]
    exact ⟨by omega,by omega,le_rfl,hx.shape,rfl⟩
  · rw [h,← l,← u,Checks]
    exact ⟨hx.checks,trivial,fun _ hh => (lt_irrefl _ hh).elim⟩
  · rw [h,← l,← u,distances,← hx.gaps]
    simpa [State.boundary,show v.hi.val+1 ≠ v.lo.val by omega] using g
  · rw [← l,hx.first,f]
  · rw [← u,hx.last,r]
  · rw [← l,← u]
    exact hx.arcs
  · rw [← l,← u]
    exact hx.cost

theorem right (hchild : Reads P X δ v T c) (h : s.level.val = v.level.val + 1)
    (l : v.lo = s.lo) (u : v.hi = s.hi) (f : v.first = s.first) (r : v.last = s.last)
    (g : s.boundary = (tau D (2^v.level.val + v.left.val), v.right.val)) :
    Reads P X δ s (.node s.lo.val .gap T) c := by
  obtain ⟨x,π,hx⟩ := hchild
  have hn := hx.ordered
  refine ⟨x,π,by rwa [← l,← u],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h,← l,← u,Marks.Tree.Shape]
    exact ⟨by omega,le_rfl,by omega,rfl,hx.shape⟩
  · rw [h,← l,← u,Checks]
    exact ⟨trivial,hx.checks,fun hh => (lt_irrefl _ hh).elim⟩
  · rw [h,← l,← u,distances,← hx.gaps]
    simpa [State.boundary,show v.lo.val ≠ v.hi.val+1 by omega] using g
  · rw [← l,hx.first,f]
  · rw [← u,hx.last,r]
  · rw [← l,← u]
    exact hx.arcs
  · rw [← l,← u]
    exact hx.cost

theorem split (hleft : Reads P X δ v T c) (hright : Reads P X δ u R d)
    (i : Fin n) (a : A)
    (h : s.level.val = v.level.val + 1) (hu : u.level.val = v.level.val)
    (l : v.lo = s.lo) (r : u.hi = s.hi) (j : v.hi = i.castSucc) (j' : u.lo = i.succ)
    (f : v.first = s.first) (b : u.last = s.last)
    (arc : P.transition i v.last a u.first)
    (check : passes δ v.right.val u.left.val (X i a))
    (g : s.boundary = (v.left.val,u.right.val)) :
    Reads P X δ s (.node (i.val+1) T R) (fun F => F i a + (c F + d F)) := by
  obtain ⟨x,π,hx⟩ := hleft
  obtain ⟨y,ρ,hy⟩ := hright
  let z := fun k : Fin n => if k.val < i.val then x k else if k = i then a else y k
  let q := fun k : Fin (n+1) => if k.val ≤ i.val then π k else ρ k
  have hL : v.hi.val = i.val := by rw [j]; rfl
  have hR : u.lo.val = i.val+1 := by rw [j']; rfl
  have hl := hx.ordered
  have hr := hy.ordered
  have hv : s.lo.val ≤ i.val := by rw [← l]; omega
  have hw : i.val < s.hi.val := by rw [← r]; omega
  have hzL (k : Fin n) (hk : k.val < i.val) : z k = x k := if_pos hk
  have hzR (k : Fin n) (hk : i.val < k.val) : z k = y k := by
    unfold z
    rw [if_neg (not_lt.mpr hk.le),if_neg (show k ≠ i by omega)]
  have hqL (k : Fin (n+1)) (hk : k.val ≤ i.val) : q k = π k := if_pos hk
  have hqR (k : Fin (n+1)) (hk : i.val < k.val) : q k = ρ k := if_neg hk.not_ge
  have hz : z i = a := by simp [z]
  refine ⟨z,q,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h,Marks.Tree.Shape]
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · simpa only [l,hL] using hx.shape
    · simpa only [hu,hR,r] using hy.shape
  · rw [h,Checks]
    have hcL := checks_congr (y := z) hx.shape hx.checks
      (fun k _ hk => (hzL k (by omega)).symm)
    have hcR := checks_congr (y := z) hy.shape hy.checks
      (fun k hk _ => (hzR k (by omega)).symm)
    refine ⟨by simpa only [l,hL] using hcL,by simpa only [hu,hR,r] using hcR,?_⟩
    intro _ _
    have hg₁ := hx.gaps
    have hg₂ := hy.gaps
    rw [l,hL] at hg₁
    rw [hu,hR,r] at hg₂
    rw [← hg₁,← hg₂,Nat.add_sub_cancel,steps_at,hz]
    exact check
  · have hg₁ := hx.gaps
    have hg₂ := hy.gaps
    rw [l,hL] at hg₁
    rw [hu,hR,r] at hg₂
    rw [h,distances,← hg₁,← hg₂]
    dsimp only
    rw [if_neg (by omega),if_neg (by omega)]
    exact g
  · rw [hqL _ hv,← l,hx.first,f]
  · rw [hqR _ hw,← r,hy.last,b]
  · intro k hk hk'
    rcases lt_trichotomy k.val i.val with hh|hh|hh
    · rw [hzL k hh,hqL _ (by simp;omega),hqL _ (by simp;omega)]
      exact hx.arcs k (by rwa [l]) (by omega)
    · have he : k = i := Fin.ext hh
      subst k
      rw [hz,hqL _ (by simp),hqR _ (by simp),← j,← j',hx.last,hy.first]
      exact arc
    · rw [hzR k hh,hqR _ (by simp;omega),hqR _ (by simp;omega)]
      exact hy.arcs k (by omega) (by rwa [r])
  · intro F
    rw [hx.cost,hy.cost,l,hL,hR,r,segment_split z F i hv hw,hz]
    rw [segment_congr (x := z) (y := x) (l := s.lo.val) (u := i.val) F
      (fun k _ hk => hzL k hk),segment_congr (x := z) (y := y) (l := i.val+1) (u := s.hi.val) F
      (fun k hk _ => hzR k hk)]

end Reads
end
end IntervalSums.Ordinary
