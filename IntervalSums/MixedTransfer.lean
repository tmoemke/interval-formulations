/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutVector
public import IntervalSums.CutWordFlow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 17. From an acyclic recursion to the joint formulation

Every derivation decodes to a point at the larger capacities, and each
point at the smaller capacities has a low-price derivation. The LP imposes
only the *average* bound on the failure charge. The derivation is the same
for the exact coordinates, served rewards and failure tests.
-/

namespace IntervalSums.MixedTransfer
open Finset Flow CutCommonWord CutCommonWord.Grammar CutVector Mixed Lift
noncomputable section

variable {Y D I S T A X : Type}

/-- Zero denotes the graph in which all tests pass. -/
def budget (ε : ℝ) (q : ℕ) := if q = 0 then 0 else (ε/4)^q

def admissible (p : Exponent) (q : ℕ) := q ≠ 0 → Anchor.AtMost q p

structure Problem (Y D I : Type) where
  inner : Y → Prop
  outer : Y → Prop
  exact : Y → D → ℝ
  reward : Y → I → ℝ

abbrev Point (D I : Type) := (D → ℝ) × (I → ℝ)

def Problem.hull (P : Problem Y D I) (valid : Y → Prop) : Set (Point D I) :=
  convexHull ℝ (Set.range fun y : {y // valid y} => (P.exact y.val, P.reward y.val))

structure Output (T D I : Type) where
  exact : D → T → ℝ
  reward : I → T → ℝ
  price : T → ℝ

def Output.estimate (O : Output T D I) (w : Result T A) (i : I) := total (O.reward i) w

variable [Fintype I] (P : Problem Y D I) (O : Output T D I)
    (G : Grammar S T A) (μ : I → ℝ) (ε : ℝ) (q : ℕ)

/-- Every accepted derivation has just one output price. Its decomposition
by request is needed for the analysis but never used by the LP. -/
structure Reads (w : Result T A) (y : Y) (fail : I → ℕ) : Prop where
  exact : ∀ d, total (O.exact d) w = P.exact y d
  price : total O.price w = ∑ i, μ i * fail i
  err : ∀ i, |P.reward y i - O.estimate w i| ≤ if fail i = 0 then ε / 4 else 1
  passes : q = 0 → ∀ i, fail i = 0

def Valid (w : Result T A) := Accepted G w.1 w.2

structure Realizes : Prop where
  sound : ∀ w, Valid G w → ∃ y fail, P.outer y ∧ Reads P O μ ε q w y fail
  complete : ∀ y, P.inner y → ∃ w fail, Valid G w ∧ Reads P O μ ε q w y fail ∧
    total O.price w ≤ budget ε q

/-- All constraints except the one price inequality and the equations
for the visible coordinates belong to the common-word flow LP. -/
def projected [Fintype S] [Fintype T] [DecidableEq S] (b : ℝ) : Set (Point D I) :=
  {z | ∃ ρ a, G.Feasible ρ a ∧ (∑ t, a t * O.price t) ≤ b ∧
    (∀ d, ∑ t, a t * O.exact d t = z.1 d) ∧ (∀ i, ∑ t, a t * O.reward i t = z.2 i)}

variable {P O G μ ε q} [Fintype X]

/-- Every sample is a valid derivation. This avoids assigning an
arbitrary original solution to an invalid zero-weight sample. -/
theorem samples [Fintype S] [Fintype T] [DecidableEq S]
    {ρ : S → ℝ} {a : T → ℝ} (h : G.Feasible ρ a) :
    ∃ (L : Law (Result T A)), L.Normal ∧ (∀ x, Valid G (L.draw x)) ∧
      ∀ f, L.avg (total f) = ∑ t, a t * f t := by
  classical
  have hn : ∑ i, h.law.weight i = 1 := by simpa [Law.Normal, Law.avg] using h.normal
  have hp : ∃ i, 0 < h.law.weight i := by
    by_contra! hle
    have hc : ∑ i, h.law.weight i ≤ 0 := sum_nonpos fun i _ => hle i
    exact (not_le_of_gt zero_lt_one) (hn ▸ hc)
  obtain ⟨i,hi⟩ := hp
  let L : Law (Result T A) := ⟨h.law.Ω, inferInstance, h.law.weight, h.law.nonneg,
    fun j => if 0 < h.law.weight j then h.law.draw j else h.law.draw i⟩
  refine ⟨L, h.normal, fun j => ?_, fun f => ?_⟩
  · dsimp [L]
    split
    · exact h.supports _ ‹_›
    · exact h.supports _ hi
  · rw [← h.avg_total]
    apply sum_congr rfl
    intro j _
    rcases (h.law.nonneg j).eq_or_lt with he|hj
    · simp [L, ← he]
    · simp [L, hj]

variable [Nonempty I] {p : Exponent}

theorem averaged {w : X → Result T A} {y : X → Y} {fail : X → I → ℕ}
    (read : ∀ x, Reads P O μ ε q (w x) (y x) (fail x))
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) (hp : admissible p q)
    (π : X → ℝ) (hn : ∀ x, 0 ≤ π x) (ht : ∑ x, π x = 1)
    (hb : ∑ x, π x * total O.price (w x) ≤ budget ε q) :
    let e := P.exact ∘ y
    let v := P.reward ∘ y
    let u := O.estimate ∘ w
    let M := mean π (fun x => (e x,v x))
    let N := mean π (fun x => (e x,u x))
    M.1 = N.1 ∧ primal id μ p (M.2-N.2) ≤ ε ∧ primal id μ p (N.2-M.2) ≤ ε := by
  intro e v u M N
  refine ⟨by simp [M,N,mean,Prod.fst_sum],?_⟩
  have hd : ReadBound id fail (ε/4) v u := fun x i => (read x).err i
  have hπ : (budgetLift μ fail (budget ε q)).Feasible π := by
    refine ⟨hn,ht,fun _ => ?_⟩
    exact le_trans (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (le_of_eq (read x).price.symm) (hn x)) hb
  by_cases h : q = 0
  · have hz := fun x => (read x).passes h
    have he : ε / 4 ≤ ε := by linarith
    exact ⟨(mean_uniform e hd hz (by positivity) hμ hs p π hπ).trans he,
      (mean_uniform e hd.symm hz (by positivity) hμ hs p π hπ).trans he⟩
  · have hq := Nat.pos_of_ne_zero h
    have hl : (ε/4)^q + budget ε q ≤ ε^q := by
      rw [budget,if_neg h]
      exact quarter_budget hq (by positivity) le_rfl
    exact ⟨mean_primal e hd (by positivity) (fun i => (hμ i).le) hs hq (hp h) hε hl π hπ,
      mean_primal e hd.symm (by positivity) (fun i => (hμ i).le) hs hq (hp h) hε hl π hπ⟩

section Flow
variable [Fintype S] [Fintype T] [DecidableEq S]

omit [Nonempty I] in
theorem output_eq {w : X → Result T A} {y : X → Y} {fail : X → I → ℕ}
    (read : ∀ x, Reads P O μ ε q (w x) (y x) (fail x))
    (π : X → ℝ) (a : T → ℝ) (ha : ∀ f, ∑ x, π x * total f (w x) = ∑ t, a t * f t) :
    mean π (fun x => (P.exact (y x),O.estimate (w x))) =
       ((fun d => ∑ t, a t * O.exact d t), (fun i => ∑ t, a t * O.reward i t)) := by
  apply Prod.ext
  · funext d
    simp only [mean,Prod.fst_sum,Prod.smul_mk]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← ha]
    exact sum_congr rfl fun x _ => congrArg (π x * ·) ((read x).exact d).symm
  · funext i
    rw [mean_eval]
    exact ha _

theorem Realizes.to_outer (h : Realizes P O G μ ε q) (hμ : ∀ i, 0 < μ i)
    (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) (hp : admissible p q) :
    Covers id μ p ε (projected O G (budget ε q)) (P.hull P.outer) := by
  rintro e v ⟨ρ,a,ha,hb,he,hv⟩
  obtain ⟨L,hn,hsupp,ht⟩ := samples ha
  choose y fail hy hr using fun x => h.sound _ (hsupp x)
  have hl : ∑ x, L.weight x = 1 := by simpa [Law.Normal,Law.avg] using hn
  have hb' : ∑ x, L.weight x * total O.price (L.draw x) ≤ budget ε q :=
    (ht O.price).trans_le hb
  have hm := averaged hr hμ hs hε hp L.weight L.nonneg hl hb'
  let t := mean L.weight (fun x => (P.exact (y x),P.reward (y x)))
  have ht' : t ∈ P.hull P.outer :=
    (convex_convexHull ℝ _).sum_mem (fun x _ => L.nonneg x) hl
      (fun x _ => subset_convexHull ℝ _ ⟨⟨y x,hy x⟩,rfl⟩)
  have eq := (output_eq hr L.weight a ht).trans (Prod.ext (funext he) (funext hv))
  dsimp only [Function.comp_apply] at hm
  rw [eq] at hm
  refine ⟨t.2,?_,hm.2.2⟩
  rw [← show t.1 = e from hm.1]
  exact ht'

theorem Realizes.from_inner [Fintype Y] (h : Realizes P O G μ ε q) (hμ : ∀ i, 0 < μ i)
    (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) (hp : admissible p q) :
    Covers id μ p ε (P.hull P.inner) (projected O G (budget ε q)) := by
  classical
  intro e v hv
  rw [Problem.hull,← simplex_proj] at hv
  obtain ⟨π,hπ,hm⟩ := hv
  choose w fail hw hr hb using fun y : {y // P.inner y} => h.complete y.val y.property
  let L : Law (Result T A) := ⟨_,inferInstance,π,hπ.nonneg,w⟩
  have hn : L.Normal := by simpa [Law.Normal,Law.avg,L] using hπ.total
  obtain ⟨ρ,a,ha,ht⟩ := of_law (G := G) L hn (fun i _ => hw i)
  have hb' : ∑ x, π x * total O.price (w x) ≤ budget ε q := by
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (hπ.nonneg x)).trans_eq ?_
    rw [← sum_mul,hπ.total,one_mul]
  have hi := averaged hr hμ hs hε hp π hπ.nonneg hπ.total hb'
  have eq := output_eq hr π a ht
  dsimp only [Function.comp_apply] at hi
  rw [hm,eq] at hi
  exact ⟨fun i => ∑ t, a t * O.reward i t, ⟨ρ,a,ha,(ht O.price).symm.trans_le hb',fun d => congrFun hi.1.symm d,
    fun _ => rfl⟩,hi.2.1⟩

theorem Realizes.formulation [Fintype Y] (h : Realizes P O G μ ε q)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) (hp : admissible p q) :
    let R := projected O G (budget ε q)
    Covers id μ p ε (P.hull P.inner) R ∧ Covers id μ p ε R (P.hull P.outer) :=
  ⟨h.from_inner hμ hs hε hp,h.to_outer hμ hs hε hp⟩

end Flow

section Objective

variable (P O μ)

def objective (y : Y) := ∑ i, μ i * P.reward y i

/-- This pays one local scalar penalty instead of imposing a constraint on means. -/
def penalized (t : T) := (∑ i, μ i * O.reward i t) - O.price t

omit [Nonempty I] in
theorem penalty_eq (w : Result T A) :
    total (penalized O μ) w = (∑ i, μ i * O.estimate w i) - total O.price w := by
  rcases w with ⟨ts,us⟩
  induction ts with
  | nil => simp [total,Output.estimate]
  | cons t ts ih =>
    simp only [total,Output.estimate,List.map_cons,List.sum_cons] at *
    rw [ih, penalized]
    simp only [mul_add,sum_add_distrib]
    ring

variable {P O μ}

omit [Nonempty I] in
theorem Reads.penalty {w : Result T A} {y : Y} {fail : I → ℕ}
    (h : Reads P O μ ε q w y fail) (hμ : ∀ i, 0 ≤ μ i)
    (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) :
    objective P μ y - ε/4 - 2*total O.price w ≤ total (penalized O μ) w ∧
    total (penalized O μ) w ≤ objective P μ y + ε/4 := by
  have hc : ∀ i, |P.reward y i - O.estimate w i| ≤ ε/4 + fail i := by
    intro i
    apply (h.err i).trans
    split
    · exact le_add_of_nonneg_right (by positivity)
    · exact (show (1:ℝ) ≤ fail i by exact_mod_cast Nat.pos_of_ne_zero ‹_›).trans
        (le_add_of_nonneg_left (by positivity))
  have hl := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (hc i)).1 (hμ i))
  have hu := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (hc i)).2 (hμ i))
  simp only [mul_neg,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    sum_neg_distrib,← sum_mul,hs,one_mul] at hl hu
  rw [penalty_eq,h.price,objective]
  constructor <;> linarith

omit [Nonempty I] in
theorem Realizes.penalty (h : Realizes P O G μ ε 1)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) :
    (∀ w, Valid G w → ∃ y, P.outer y ∧
      total (penalized O μ) w ≤ objective P μ y + ε/4) ∧
    (∀ y, P.inner y → ∃ w, Valid G w ∧
      objective P μ y - 3*ε/4 ≤ total (penalized O μ) w) := by
  constructor
  · intro w hw
    obtain ⟨y,f,hy,hr⟩ := h.sound w hw
    exact ⟨y,hy,(hr.penalty hμ hs hε).2⟩
  · intro y hy
    obtain ⟨w,f,hw,hr,hb⟩ := h.complete y hy
    simp [budget] at hb
    exact ⟨w, hw, by linarith [(hr.penalty hμ hs hε).1]⟩

omit [Nonempty I] in
theorem Realizes.best (h : Realizes P O G μ ε 1)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε)
    (w : Result T A) (hw : Valid G w)
    (best : ∀ z, Valid G z → total (penalized O μ) z ≤ total (penalized O μ) w) :
    ∃ y fail, P.outer y ∧ Reads P O μ ε 1 w y fail ∧
      ∀ z, P.inner z → objective P μ z - ε ≤ objective P μ y := by
  obtain ⟨y,f,hy,hr⟩ := h.sound w hw
  refine ⟨y,f,hy,hr,fun z hz => ?_⟩
  obtain ⟨u,hu,hl⟩ := (h.penalty hμ hs hε).2 z hz
  linarith only [hl,best u hu,(hr.penalty hμ hs hε).2]

end Objective

end
end IntervalSums.MixedTransfer
