/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCommonWord
public import IntervalSums.Flow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 15. The flow formulation for arbitrary ordered rules

There is one nonnegative mass for each rule and one for each possible
root. The balance equations count occurrences, including repeated
occurrences of one state in a single rule. We extend the binary sampler
in IntervalSums.FlowGlue to forests with any number of parts.
-/

namespace IntervalSums.CutCommonWord
open Flow Finset
noncomputable section
variable {S T A : Type} {G : Grammar S T A}

theorem Derives.append {ps qs ts us w x} (d : Derives G ps ts w)
    (e : Derives G qs us x) : Derives G (ps ++ qs) (ts ++ us) (w ++ x) := by
  induction d with
  | nil => exact e
  | letter a _ ih => exact .letter a ih
  | child t l _ _ ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .child t l ih

namespace Grammar

abbrev Result (T A : Type) := List T × List A

def Valid (G : Grammar S T A) (s : S) (x : Result T A) := Derives G [.inl s] x.1 x.2

def total (f : T → ℝ) (x : Result T A) := (x.1.map f).sum

def kidsum (g : S → ℝ) : List (S ⊕ A) → ℝ
  | [] => 0
  | .inl s :: ps => g s + kidsum g ps
  | .inr _ :: ps => kidsum g ps

def mult [DecidableEq S] (ps : List (S ⊕ A)) (s : S) :=
  kidsum (fun x => if x = s then 1 else 0) ps

section Counts
variable [DecidableEq S]

theorem mult_nonneg (ps : List (S ⊕ A)) (s : S) : 0 ≤ mult ps s := by
  unfold mult
  induction ps with
  | nil => exact le_rfl
  | cons z ps ih =>
    cases z with
    | inr _ => exact ih
    | inl x => rw [kidsum]; exact add_nonneg (by split <;> norm_num) ih

theorem mult_pos {ps : List (S ⊕ A)} {s : S} (h : Sum.inl s ∈ ps) :
    0 < mult ps s := by
  induction ps with
  | nil => simp at h
  | cons z ps ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · simp only [mult, kidsum, if_true]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mult_nonneg ps s)
    · cases z with
      | inr _ => exact ih hx
      | inl x =>
        rw [mult, kidsum]
        exact add_pos_of_nonneg_of_pos (by split <;> norm_num) (ih hx)

theorem reconstruct [Fintype S] (ps : List (S ⊕ A)) (g : S → ℝ) :
    ∑ s, mult ps s * g s = kidsum g ps := by
  unfold mult
  induction ps with
  | nil => simp [kidsum]
  | cons z ps ih =>
    cases z <;> simp [kidsum, add_mul, sum_add_distrib, ite_mul, ih]

end Counts

theorem telescope {ps ts w} (d : Derives G ps ts w) (g : S → ℝ) :
    (ts.map (fun t => g (G.src t) - kidsum g (G.parts t))).sum = kidsum g ps := by
  induction d with
  | nil => simp [kidsum]
  | letter a _ ih => exact ih
  | child t _ _ ih ih' =>
    rw [List.map_cons, List.map_append, List.sum_cons, List.sum_append, ih, ih',
        kidsum, ← add_assoc, sub_add_cancel]

def forest (K : S → Law (Result T A)) : List (S ⊕ A) → Law (Result T A)
  | [] => Law.pure ([], [])
  | .inr a :: ps => (forest K ps).map fun x => (x.1, a :: x.2)
  | .inl s :: ps => (K s).pair (forest K ps) (fun u v => (u.1 ++ v.1, u.2 ++ v.2))

variable {K K' : S → Law (Result T A)} {ps : List (S ⊕ A)}

theorem forest_congr (h : ∀ s, Sum.inl s ∈ ps → K s = K' s) :
    forest K ps = forest K' ps := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    have he := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    cases z with
    | inr _ => rw [forest, forest, he]
    | inl s => rw [forest, forest, he, h s (by simp)]

theorem forest_normal (h : ∀ s, Sum.inl s ∈ ps → (K s).Normal) :
    (forest K ps).Normal := by
  induction ps with
  | nil => simp [Law.Normal, forest]
  | cons z ps ih =>
    have hn := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    cases z with
    | inr _ => rw [forest]; exact hn
    | inl s =>
      rw [Law.Normal, forest, Law.pair_avg]
      simp only [show (forest K ps).avg (fun _ => 1) = 1 from hn]
      exact h s (by simp)

theorem forest_support (h : ∀ s, Sum.inl s ∈ ps → (K s).Supports (G.Valid s)) :
    (forest K ps).Supports (fun x => Derives G ps x.1 x.2) := by
  induction ps with
  | nil => rw [forest]; exact fun _ _ => .nil
  | cons z ps ih =>
    have hd := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    cases z with
    | inr a => rw [forest]; exact fun i hi => .letter a (hd i hi)
    | inl s =>
      rw [forest]
      exact Law.pair_support _ _ (h s (by simp)) hd _ (fun _ _ h₁ h₂ =>
        Derives.append h₁ h₂)

theorem forest_avg (h : ∀ s, Sum.inl s ∈ ps → (K s).Normal) (f : T → ℝ) :
    (forest K ps).avg (total f) = kidsum (fun s => (K s).avg (total f)) ps := by
  induction ps with
  | nil => simp [forest, total, kidsum]
  | cons z ps ih =>
    have hn : ∀ s, Sum.inl s ∈ ps → (K s).Normal :=
      fun s hs => h s (List.mem_cons_of_mem _ hs)
    cases z with
    | inr _ => rw [forest]; exact ih hn
    | inl s =>
      rw [forest, Law.pair_avg, kidsum]
      have hsum (x y : Result T A) : total f (x.1 ++ y.1, x.2 ++ y.2) =
          total f x + total f y := by simp [total]
      simp only [hsum, Law.avg_add, Law.avg_const _ (forest_normal hn),
        Law.avg_const _ (h s (by simp)), ih hn]

def graft (G : Grammar S T A) (t : T) (K : S → Law (Result T A)) :=
  (forest K (G.parts t)).map fun x => (t :: x.1, x.2)

theorem graft_support {t : T}
    (h : ∀ s, Sum.inl s ∈ G.parts t → (K s).Supports (G.Valid s)) :
    (G.graft t K).Supports (G.Valid (G.src t)) := by
  intro i hi
  have hd := Derives.child t (forest_support h i hi) Derives.nil
  simp only [List.append_nil] at hd
  exact hd

theorem graft_avg {t : T} (h : ∀ s, Sum.inl s ∈ G.parts t → (K s).Normal) (f : T → ℝ) :
    (G.graft t K).avg (total f) = f t + kidsum (fun s => (K s).avg (total f)) (G.parts t) := by
  rw [graft, Law.map_avg]
  change (forest K (G.parts t)).avg (fun x => f t + total f x) = _
  rw [Law.avg_add, Law.avg_const _ (forest_normal h), forest_avg h]

variable [DecidableEq S] [Fintype T]

variable (G : Grammar S T A)

def mass (a : T → ℝ) (s : S) : ℝ := ∑ t : { t // G.src t = s }, a t.val

structure Feasible [Fintype S] (ρ : S → ℝ) (a : T → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ a t
  root_nonneg : ∀ s, 0 ≤ ρ s
  root_support : ∀ s, 0 < ρ s → G.root s
  root_total : ∑ s, ρ s = 1
  balance : ∀ s, G.mass a s = ρ s + ∑ t, a t * mult (G.parts t) s

variable [Fintype S] {ρ : S → ℝ} {a : T → ℝ}

theorem mass_test (a : T → ℝ) (g : S → ℝ) :
    ∑ s, G.mass a s * g s = ∑ t, a t * g (G.src t) := by
  rw [← Fintype.sum_fiberwise G.src (fun t => a t * g (G.src t))]
  refine sum_congr rfl fun s _ => ?_
  rw [mass, sum_mul]
  exact sum_congr rfl fun t _ => by rw [t.property]

variable {G}

theorem Feasible.test (ha : G.Feasible ρ a) (g : S → ℝ) :
    ∑ s, G.mass a s * g s = ∑ s, ρ s * g s + ∑ t, a t * kidsum g (G.parts t) := by
  simp only [ha.balance, add_mul, sum_add_distrib, sum_mul, mul_assoc]
  congr 1
  rw [sum_comm]
  simp only [← mul_sum, reconstruct]

theorem Feasible.telescope (ha : G.Feasible ρ a) (g : S → ℝ) :
    ∑ t, a t * (g (G.src t) - kidsum g (G.parts t)) = ∑ s, ρ s * g s := by
  simp only [mul_sub, sum_sub_distrib, ← G.mass_test, ha.test, add_sub_cancel_right]

theorem feasible_of_test (ha : ∀ t, 0 ≤ a t) (hρ : ∀ s, 0 ≤ ρ s)
    (hs : ∀ s, 0 < ρ s → G.root s) (h1 : ∑ s, ρ s = 1)
    (h : ∀ g, ∑ t, a t * (g (G.src t) - kidsum g (G.parts t)) = ∑ s, ρ s * g s) :
    G.Feasible ρ a := by
  refine ⟨ha, hρ, hs, h1, fun s => ?_⟩
  have hh (g : S → ℝ) := h g
  simp only [mul_sub, sum_sub_distrib, ← G.mass_test] at hh
  have ht := hh (fun y => if y = s then 1 else 0)
  rw [sub_eq_iff_eq_add] at ht
  simpa [mul_ite, mult] using ht

namespace Feasible
variable (h : G.Feasible ρ a)
include h

theorem mass_nonneg (s : S) : 0 ≤ G.mass a s := sum_nonneg fun _ _ => h.nonneg _

theorem mass_ge_root (s : S) : ρ s ≤ G.mass a s := by
  rw [h.balance]
  exact le_add_of_nonneg_right (sum_nonneg fun t _ => mul_nonneg (h.nonneg t)
    (mult_nonneg (G.parts t) s))

theorem mass_ge {s : S} {t : T} (ht : G.src t = s) : a t ≤ G.mass a s :=
  single_le_sum (f := fun u : {u // G.src u = s} => a u.val) (fun _ _ => h.nonneg _)
    (mem_univ ⟨t, ht⟩)

theorem child_pos {s : S} {t : T} (ht : 0 < a t) (hx : Sum.inl s ∈ G.parts t) :
    0 < G.mass a s := by
  rw [h.balance]
  exact add_pos_of_nonneg_of_pos (h.root_nonneg s)
    ((mul_pos ht (mult_pos hx)).trans_le
      (single_le_sum (f := fun u => a u * mult (G.parts u) s)
        (fun u _ => mul_nonneg (h.nonneg u) (mult_nonneg (G.parts u) s)) (mem_univ t)))

/-- Zero-mass states need no arbitrary legal completion. They get a zero law. -/
def step (h : G.Feasible ρ a) (K : S → Law (Result T A)) (s : S) : Law (Result T A) :=
  Law.mix (fun t : { t // G.src t = s } => a t.val / G.mass a s)
    (fun t => div_nonneg (h.nonneg t.val) (h.mass_nonneg s)) (fun t => G.graft t.val K)

theorem step_congr (s : S) (he : ∀ x, G.height x < G.height s → K x = K' x) :
    h.step K s = h.step K' s := by
  unfold step
  congr 1
  funext t
  unfold graft
  congr 1
  apply forest_congr
  intro x hx
  exact he x (by simpa only [t.property] using G.down t.val x hx)

def iter (h : G.Feasible ρ a) : ℕ → S → Law (Result T A)
  | 0 => fun _ => .empty _
  | n+1 => h.step (iter h n)

theorem iter_stable (n : ℕ) (s : S) (hs : G.height s < n) :
    h.iter (n+1) s = h.iter n s := by
  induction n generalizing s with
  | zero => exact (Nat.not_lt_zero _ hs).elim
  | succ n ih =>
    change h.step (h.step (h.iter n)) s = h.step (h.iter n) s
    apply step_congr
    exact fun x hx => ih x (lt_of_lt_of_le hx (Nat.le_of_lt_succ hs))

def kernel (h : G.Feasible ρ a) := h.iter ((∑ s, G.height s) + 1)

theorem kernel_eq (s : S) : h.kernel s = h.step h.kernel s := by
  unfold kernel
  exact (h.iter_stable _ s (Nat.lt_succ_of_le
    (single_le_sum (f := G.height) (fun _ _ => Nat.zero_le _) (mem_univ s)))).symm

theorem kernel_spec (s : S) (hs : 0 < G.mass a s) :
    (h.kernel s).Normal ∧ (h.kernel s).Supports (G.Valid s) := by
  suffices hh : ∀ n : ℕ, ∀ s, G.height s < n → 0 < G.mass a s →
      (h.kernel s).Normal ∧ (h.kernel s).Supports (G.Valid s) from
    hh _ _ (Nat.lt_succ_self _) hs
  intro n
  induction n with
  | zero => exact fun _ hx => (Nat.not_lt_zero _ hx).elim
  | succ n ih =>
    intro x hx hm
    have child (t : {t // G.src t = x}) (hp : 0 < a t.val / G.mass a x)
        (y : S) (hy : Sum.inl y ∈ G.parts t.val) :
        (h.kernel y).Normal ∧ (h.kernel y).Supports (G.Valid y) := by
      have hyx := G.down t.val y hy
      rw [t.property] at hyx
      rw [lt_div_iff₀ hm, zero_mul] at hp
      exact ih y (hyx.trans_le (Nat.le_of_lt_succ hx)) (h.child_pos hp hy)
    rw [h.kernel_eq x, step]
    constructor
    · apply Law.mix_normal
      · simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hm.ne'
      · exact fun t hp => forest_normal (ps := G.parts t.val) fun y hy => (child t hp y hy).1
    · apply Law.mix_support
      intro t hp
      have hh := graft_support (G := G) (K := h.kernel) (t := t.val)
        (fun y hy => (child t hp y hy).2)
      rwa [t.property] at hh

theorem kernel_total (s : S) (f : T → ℝ) :
    G.mass a s * (h.kernel s).avg (total f) =
      ∑ t : { t // G.src t = s }, a t.val * (f t.val +
        kidsum (fun x => (h.kernel x).avg (total f)) (G.parts t.val)) := by
  conv_lhs => rw [h.kernel_eq s, step, Law.mix_avg, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rcases (h.nonneg t.val).eq_or_lt with he | hp
  · simp [← he]
  · have hm := hp.trans_le (h.mass_ge t.property)
    rw [graft_avg (fun y hy => (h.kernel_spec y (h.child_pos hp hy)).1),
      ← mul_assoc, mul_div_cancel₀ _ hm.ne']

def law (h : G.Feasible ρ a) : Law (Result T A) := Law.mix ρ h.root_nonneg h.kernel

theorem normal : h.law.Normal :=
  Law.mix_normal ρ h.root_nonneg h.kernel h.root_total
    fun s hp => (h.kernel_spec s (hp.trans_le (h.mass_ge_root s))).1

theorem supports : h.law.Supports (fun x => Accepted G x.1 x.2) := by
  apply Law.mix_support
  intro s hp i hi
  exact ⟨s,h.root_support s hp,(h.kernel_spec s (hp.trans_le (h.mass_ge_root s))).2 i hi⟩

/-- All additive outputs are realized by one distribution. -/
theorem avg_total (f : T → ℝ) :
    h.law.avg (total f) = ∑ t, a t * f t := by
  let E := fun s => (h.kernel s).avg (total f)
  have he := (h.test E).symm
  have hs : ∑ s, G.mass a s * E s = ∑ t, a t * (f t + kidsum E (G.parts t)) := by
    refine Eq.trans ?_ (Fintype.sum_fiberwise G.src (fun t => a t * (f t + kidsum E (G.parts t))))
    exact sum_congr rfl fun s _ => h.kernel_total s f
  rw [hs] at he
  simp only [mul_add, sum_add_distrib] at he
  rw [law, Law.mix_avg]
  exact add_right_cancel he

end Feasible

/-- The imbalance of one sampled derivation is one unit at its root.
This also identifies the root when the word is empty. -/
def residual (G : Grammar S T A) (g : S → ℝ) : Result T A → ℝ :=
  total (fun t => g (G.src t) - kidsum g (G.parts t))

omit [DecidableEq S] [Fintype T] [Fintype S] in
theorem at_root {x : Result T A} {s : S} (d : G.Valid s x) (g : S → ℝ) :
    G.residual g x = g s := by
  simpa only [kidsum, add_zero] using! telescope d g

omit [DecidableEq S] [Fintype S] in
theorem rules_of_law (L : Law (Result T A)) :
    ∃ a : T → ℝ, (∀ t, 0 ≤ a t) ∧ ∀ f, L.avg (total f) = ∑ t, a t * f t := by
  classical
  let ind (t u : T) : ℝ := if u = t then 1 else 0
  refine ⟨fun t => L.avg (total (ind t)), fun t => L.avg_nonneg ?_, fun f => ?_⟩
  · intro i _
    unfold total
    exact List.sum_nonneg fun v hv => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      unfold ind
      split <;> norm_num
  have hs (ts : List T) :
      (ts.map f).sum = ∑ t, (ts.map (ind t)).sum * f t := by
    induction ts with
    | nil => simp
    | cons u ts ih =>
      simp [ind, List.sum_cons, add_mul, sum_add_distrib, ite_mul] at ih ⊢
      exact ih
  simp only [Law.avg, total, sum_mul, mul_assoc]
  rw [sum_comm (s := (univ : Finset T))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← hs]

/-- From a distribution on valid derivations to the balance equations. -/
theorem of_law (L : Law (Result T A)) (hn : L.Normal)
    (hs : L.Supports (fun x => Accepted G x.1 x.2)) :
    ∃ (ρ : S → ℝ) (a : T → ℝ), G.Feasible ρ a ∧
        ∀ f, L.avg (total f) = ∑ t, a t * f t := by
  obtain ⟨a,ha,he⟩ := rules_of_law L
  let ind (s u : S) : ℝ := if u = s then 1 else 0
  let r (s : S) := L.avg (G.residual (ind s))
  have hr (g : S → ℝ) : ∑ s, r s * g s = L.avg (G.residual g) := by
    have mul (s : S) : r s * g s = L.avg (fun x => G.residual (ind s) x * g s) := by
      simp only [r, Law.avg, sum_mul, mul_assoc]
    simp_rw [mul]
    rw [← L.avg_sum]
    apply L.avg_congr
    intro i hi
    obtain ⟨s,_,hd⟩ := hs i hi
    have hv : G.Valid s (L.draw i) := hd
    simp [at_root hv, ind, ite_mul]
  refine ⟨r,a,feasible_of_test ha ?_ ?_ ?_ ?_,he⟩
  · intro s
    apply L.avg_nonneg
    intro i hi
    obtain ⟨u,_,hd⟩ := hs i hi
    rw [at_root (s := u) hd]
    unfold ind
    split <;> norm_num
  · intro s hp
    by_contra hf
    have hz : r s = 0 := by
      refine (L.avg_congr (g := fun _ => 0) ?_).trans (L.avg_const hn 0)
      intro i hi
      obtain ⟨u,hu,hd⟩ := hs i hi
      rw [at_root (s := u) hd]
      exact if_neg (by rintro rfl; contradiction)
    exact hp.ne' hz
  · have hz := hr (fun _ => 1)
    simp only [mul_one] at hz
    rw [hz]
    refine (L.avg_congr (g := fun _ => 1) ?_).trans hn
    intro i hi
    obtain ⟨s,_,hd⟩ := hs i hi
    exact at_root (s := s) hd _
  · intro g
    rw [hr, residual, he]

theorem formulation (G : Grammar S T A) (a : T → ℝ) :
    (∃ ρ, G.Feasible ρ a) ↔ ∃ L : Law (Result T A), L.Normal ∧
      L.Supports (fun x => Accepted G x.1 x.2) ∧ ∀ f, L.avg (total f) = ∑ t, a t * f t := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨h.law,h.normal,h.supports,h.avg_total⟩
  · rintro ⟨L,hn,hs,he⟩
    obtain ⟨ρ,b,h,hb⟩ := of_law L hn hs
    have eq : a = b := by
      classical
      funext t
      have hh := (he (fun u => if u = t then 1 else 0)).symm.trans (hb _)
      simpa [mul_ite] using hh
    exact ⟨ρ,eq.symm ▸ h⟩

end Grammar

open Grammar
variable {V E : Type}

/-- The LP for a common word. A single law on compatible pairs realizes
every output coordinate at once. The proof also covers empty rule lists,
zero mass at a state, and repeated occurrences in a child list. -/
theorem common_formulation [Fintype S] [Fintype V] [Fintype T] [Fintype E]
    [DecidableEq S] [DecidableEq V] (G : Grammar S T A) (H : Graph V E A)
    (value : (T → ℝ) → (E → ℝ) → ℝ) :
    (∃ (ρ : State S V → ℝ) (a : Rule G H → ℝ), (product H G).Feasible ρ a ∧
      ∀ g f, value g f = ∑ t, a t * output G H g f t) ↔
    ∃ L : Law (List T × List E), L.Normal ∧
      L.Supports (fun x => Accepted G x.1 (x.2.map H.label) ∧ Accepts H x.2) ∧
      ∀ g f, value g f = L.avg (fun x => (x.1.map g).sum + (x.2.map f).sum) := by
  constructor
  · rintro ⟨ρ,a,h,hv⟩
    refine ⟨h.law.map (fun x => (x.1.map Sigma.fst,x.2)), h.normal, ?_, ?_⟩
    · exact fun i hi => project (h.supports i hi)
    intro g f
    rw [hv, ← h.avg_total, Law.map_avg]
    exact h.law.avg_congr fun i hi => additive (h.supports i hi) g f
  · rintro ⟨L,hn,hs,hv⟩
    classical
    have lift (x : List T × List E) : ∃ zs : List (Rule G H),
        (Accepted G x.1 (x.2.map H.label) ∧ Accepts H x.2) →
          Accepted (product H G) zs x.2 ∧ zs.map Sigma.fst = x.1 := by
      by_cases h : Accepted G x.1 (x.2.map H.label) ∧ Accepts H x.2
      · obtain ⟨z,hz⟩ := (common_word G H x.1 x.2).mpr h
        exact ⟨z,fun _ => hz⟩
      · exact ⟨[],fun h' => (h h').elim⟩
    choose z hz using lift
    let K := L.map (fun x => (z x,x.2))
    have ht : K.Supports (fun x => Accepted (product H G) x.1 x.2) :=
      fun i hi => (hz _ (hs i hi)).1
    obtain ⟨ρ,a,h,ha⟩ := of_law K hn ht
    refine ⟨ρ,a,h,fun g f => ?_⟩
    rw [hv, ← ha]; unfold K; rw [Law.map_avg]
    apply L.avg_congr
    intro i hi
    obtain ⟨hd,he⟩ := hz _ (hs i hi)
    exact (by simpa only [he] using! (additive hd g f).symm)

end
end IntervalSums.CutCommonWord
