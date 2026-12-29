/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One common recursion and one projection

The selector certifies a served request by pointing to the letter at its
offer. The path supplies the price and the two counters of that letter.
The product keeps the order of the letters while adding both outputs.
-/

namespace IntervalSums.MixedService
open CutCommonWord CutCommonWord.Grammar MixedTransfer Service CutPaths
noncomputable section

variable {V G I S R : Type} {n B : ℕ} (X : Input V G I n)

/-- A scan of the requests with an additive vector of decisions and reports. -/
structure Selector (S R G I : Type) (n B : ℕ) where
  gram : Grammar S R (Letter G n B)
  served : I → R → ℝ
  estimate : I → R → ℝ

variable (D : Selector S R G I n B) (ε : ℝ) (T : Tables Unit I)

/-- An unserved request contributes zero. The same opening certifies both
eligibility for service and the value reported on acceptance. -/
def Emission (ts : List R) (x : X.Expanded B) (z : I → Bool) : Prop :=
  ∀ i, (ts.map (D.served i)).sum = bit (z i) ∧
    if z i then ∃ j : Fin (n+1), X.a i < j.val ∧ j.val ≤ X.b i ∧
      X.opening (x.1.val j) = true ∧
      (ts.map (D.estimate i)).sum = X.report ε T i (X.letters ε x j)
    else (ts.map (D.estimate i)).sum = 0

variable [Fintype I] (d : ℕ) (μ : I → ℝ) (q : ℕ)

/-- Capacity tests affect the interval choices alone. The completeness
direction works for every lift of a feasible word. -/
structure Selects : Prop where
  sound : ∀ ts (x : X.Expanded B), Accepted D.gram ts (List.ofFn (X.letters ε x)) →
    ∃ z, Fits n X.a X.b X.u z ∧ Emission X D ε T ts x z
  complete : ∀ (x : X.Expanded B) z, (X.problem d).inner (x.1,z) →
    ∃ ts, Accepted D.gram ts (List.ofFn (X.letters ε x)) ∧ Emission X D ε T ts x z

abbrev JointRule := Rule D.gram (X.reports B q ε T)

abbrev joint := product (X.reports B q ε T) D.gram

def Input.readArc (c : PathCoord G n) (e : Letter G n B) : ℝ := by
  classical
  exact Sum.elim (fun d => if e.1 = d.1 then (if e.2.1 = d.2 then 1 else 0) else 0)
    (fun j => if e.1 = j then bit (X.opening e.2.1) else 0) c

def Input.readPrice (e : Letter G n B) : ℝ :=
  CutLocal.price (X.machine ε) T μ e.1.val e.2.2.1 e.2.2.2

def out : Output (JointRule X D ε T q) (Exact G I n) I where
  exact := Sum.elim
    (fun c => output D.gram (X.reports B q ε T) 0 (X.readArc c))
    (fun i => output D.gram (X.reports B q ε T) (D.served i) 0)
  price := output D.gram (X.reports B q ε T) 0 (X.readPrice ε T μ)
  reward i := output D.gram (X.reports B q ε T) (D.estimate i) 0

omit [Fintype I] in
theorem Input.readArc_eq (x : X.Expanded B) (c : PathCoord G n) :
    ((List.ofFn (X.letters ε x)).map (X.readArc c)).sum = X.coord x.1 c := by
  classical
  rw [List.map_ofFn,List.sum_ofFn]
  cases c <;> simp [Function.comp,letters,readArc,coord,CutLocal.transition,base]

theorem Input.readPrice_eq (x : X.Expanded B) :
    ((List.ofFn (X.letters ε x)).map (X.readPrice ε T μ)).sum =
      ∑ i, μ i * (X.machine ε).bad T x i := by
  rw [List.map_ofFn,List.sum_ofFn]
  exact (CutLocal.charge_eq (X.machine ε) T μ x).symm

variable {X D ε T d μ q} {ts : List R} {x : X.Expanded B} {z : I → Bool}

omit [Fintype I] in
theorem Emission.lit (he : Emission X D ε T ts x z) : X.Lit x.1 z := by
  intro i hi
  have hh := (he i).2
  rw [if_pos hi] at hh
  obtain ⟨j,ha,hb,hj,_⟩ := hh
  exact (X.hits_iff x.1 i).mpr ⟨j,ha,hb,hj⟩

omit [Fintype I] in
theorem Emission.err (he : Emission X D ε T ts x z) (hε : 0 < ε) (i : I) :
    |bit (z i) * X.gain x.1 i - (ts.map (D.estimate i)).sum| ≤
      if (X.machine ε).bad T x i = 0 then ε/4 else 1 := by
  have hh := (he i).2
  by_cases hi : z i = true
  · rw [if_pos hi] at hh
    obtain ⟨j,ha,hb,_,h⟩ := hh
    rw [bit,if_pos hi,one_mul,h]
    exact X.report_error hε T x i j ha hb
  · rw [if_neg hi] at hh
    rw [bit,if_neg hi,zero_mul,hh,sub_zero,abs_zero]
    split <;> positivity

omit [Fintype I] in
private theorem zero_sum {U : Type} (l : List U) : (l.map (0 : U → ℝ)).sum = 0 := by
  induction l <;> simp_all

theorem read_product {us : List (JointRule X D ε T q)}
    (hd : Accepted (joint X D ε T q) us (List.ofFn (X.letters ε x)))
    (he : Emission X D ε T (us.map Sigma.fst) x z) (hε : 0 < ε)
    (hp : q = 0 → ∀ i, (X.machine ε).bad T x i = 0) :
    Reads (X.problem d) (out X D ε T μ q) μ ε q
      (us,List.ofFn (X.letters ε x)) (x.1,z) ((X.machine ε).bad T x) := by
  refine ⟨?_,?_,?_,hp⟩
  · rintro (c|i)
    · change (us.map (output _ _ 0 (X.readArc c))).sum = X.coord x.1 c
      rw [additive hd,zero_sum,zero_add,X.readArc_eq]
    · change (us.map (output _ _ (D.served i) 0)).sum = bit (z i)
      rw [additive hd,zero_sum,add_zero]
      exact (he i).1
  · change (us.map (output _ _ 0 (X.readPrice ε T μ))).sum = _
    rw [additive hd,zero_sum,zero_add,X.readPrice_eq]
  · intro i
    change |bit (z i) * X.gain x.1 i - (us.map (output _ _ (D.estimate i) 0)).sum| ≤ _
    rw [additive hd,zero_sum,add_zero]
    exact he.err hε i

theorem Selects.realizes (h : Selects X D ε T d) (hε : 0 < ε)
    (ht : X.Good B q ε μ T) :
    Realizes (X.problem d) (out X D ε T μ q) (joint X D ε T q) μ ε q := by
  constructor
  · rintro ⟨us,es⟩ hd
    change Accepted (product (X.reports B q ε T) D.gram) us es at hd
    obtain ⟨hD,hg⟩ := project hd
    obtain ⟨x,hp,rfl⟩ := (X.accepts_iff q ε T es).mp hg
    change Accepted D.gram (us.map Sigma.fst) ((List.ofFn (X.letters ε x)).map id) at hD
    rw [List.map_id] at hD
    obtain ⟨z,hf,he⟩ := h.sound _ x hD
    exact ⟨(x.1,z),_,⟨he.lit,hf⟩,read_product hd he hε hp⟩
  · rintro ⟨y,z⟩ hy
    obtain ⟨x,rfl,hp,hb⟩ := ht.lift y
    obtain ⟨ts,hd,he⟩ := h.complete x z hy
    have hg := (X.accepts_iff q ε T (List.ofFn (X.letters ε x))).mpr ⟨x,hp,rfl⟩
    obtain ⟨us,hu,rfl⟩ := (common_word D.gram (X.reports B q ε T) ts
        (List.ofFn (X.letters ε x))).mpr ⟨by
          change Accepted D.gram ts ((List.ofFn (X.letters ε x)).map id)
          rwa [List.map_id],hg⟩
    have hr := read_product (μ := μ) (d := d) hu he hε hp
    exact ⟨(us,_),_,hu,hr,hr.price.trans_le hb⟩


end
end IntervalSums.MixedService
