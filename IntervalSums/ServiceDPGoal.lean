/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceDPBound
public import IntervalSums.ServiceCorollary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the actual path and served set

The witness is a sparse list of named exact coordinates. A path is
specified by pairs of layer and arc name, so parallel arcs remain
distinct. Service is specified by the identifiers of the served requests.
-/
namespace IntervalSums.ServiceDP
open MixedService MixedTransfer CutCommonWord Machine Service
noncomputable section

variable {V G I S T A D : Type} {n : ℕ}

theorem weight_nonneg (d : D) (l : List D) : 0 ≤ weight d l := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    rw [show a :: l = [a] ++ l by rfl,weight_append]
    exact add_nonneg (by simp [weight]; split <;> norm_num) ih

theorem mem_weight (d : D) (l : List D) : d ∈ l ↔ 0 < weight d l := by
  classical
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    rw [List.mem_cons,show a :: l = [a] ++ l by rfl,weight_append]
    by_cases h : d = a
    · subst a
      simp only [eq_self, true_or, true_iff]
      exact add_pos_of_pos_of_nonneg (by simp [weight]) (weight_nonneg _ _)
    · rw [or_iff_right h,show weight d [a] = 0 by simp [weight,Ne.symm h],zero_add,ih]

theorem nodup_weight {l : List D} (h : ∀ d, weight d l ≤ 1) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons]
    have hb (d : D) : weight d [a] + weight d l ≤ 1 := by rw [← weight_append]; exact h d
    constructor
    · intro ha
      have := hb a
      rw [show weight a [a] = 1 by simp [weight]] at this
      linarith only [this,(mem_weight a l).mp ha]
    · exact ih (fun d => (le_add_of_nonneg_left (weight_nonneg d [a])).trans (hb d))

theorem weight_total (d : D) (f : T → List D) (ts : List T) :
    weight d (ts.flatMap f) = (ts.map (fun t => weight d (f t))).sum := by
  induction ts with
  | nil => simp [weight]
  | cons t ts ih => rw [List.flatMap_cons,weight_append,ih,List.map_cons,List.sum_cons]

variable [Fintype I] (X : Input V G I n) (k : ℕ)

def Witness (l : List (Exact G I n)) (y : X.Path × (I → Bool)) :=
  l.Nodup ∧ (∀ j a, .inl (.inl (j,a)) ∈ l ↔ y.1.val j = a) ∧
  (∀ j, .inl (.inr j) ∈ l ↔ X.opening (y.1.val j) = true) ∧
  (∀ i, .inr i ∈ l ↔ y.2 i = true)

def Goal (η ε : ℝ) (μ : I → ℝ) (name : Exact G I n → Tape) (out : Tape) :=
  let P := X.problem k
  (out = TreeDP.encode none ∧ ¬∃ z, P.outer z) ∨
    ∃ (y : X.Path × (I → Bool)) (l : List (Exact G I n)) (r : ℚ),
      out = TreeDP.encode (some (r,table name l)) ∧ Witness X l y ∧ P.outer y ∧
      ∀ z, P.outer z → (1-η) * MixedTransfer.objective P μ z - ε ≤ MixedTransfer.objective P μ y

theorem witness_of_weight (y : X.Path × (I → Bool)) (l : List (Exact G I n))
    (h : ∀ d, weight d l = (X.problem k).exact y d) : Witness X l y := by
  classical
  refine ⟨nodup_weight ?_,?_,?_,?_⟩
  · intro d
    rw [h]
    rcases d with (⟨j,a⟩|j)|i <;> simp [Input.problem,Input.coord,bit] <;> split <;> norm_num
  · intro j a
    rw [mem_weight,h]
    by_cases he : y.1.val j = a <;> simp [Input.problem,Input.coord,he]
  · intro j
    rw [mem_weight,h]
    cases he : X.opening (y.1.val j) <;> simp [Input.problem,Input.coord,bit,he]
  · intro i
    rw [mem_weight,h]
    cases he : y.2 i <;> simp [Input.problem,bit,he]

variable {Γ : Grammar S T A} {O : Output T (Exact G I n) I}
    {η ε : ℝ} {μ : I → ℝ}

theorem correct (d : Data Γ (Exact G I n))
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (k : ℝ) ≤ η * X.u j)
    (h : Realizes (X.problem k) O Γ μ ε 1)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε)
    (hp : ∀ t, (d.price t : ℝ) = penalized O μ t)
    (hm : ∀ t c, weight c (d.outputs t) = O.exact c t) :
    Goal X k η ε μ d.name d.output := by
  cases e : d.answer with
  | none =>
    refine Or.inl ⟨d.none_output e,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨z',hz',_⟩ := X.thin_objective hη hη' hd μ z hz
    obtain ⟨w,_,hw,_,_⟩ := h.complete _ hz'
    exact d.absent e ⟨_,_,hw⟩
  | some p =>
    obtain ⟨x,r⟩ := p
    obtain ⟨ws,ha,_,hb⟩ := d.maximum _ hp e
    obtain ⟨y,f,hy,hr,hz⟩ := X.service_best hη hη' hd h hμ hs hε
      (preorder x,ws) ha hb
    refine Or.inr ⟨y,_,r,d.found_output e,witness_of_weight X k _ _ ?_,hy,hz⟩
    intro c
    rw [weight_total,← hr.exact,Grammar.total]
    exact congrArg List.sum (List.map_congr_left (fun t _ => hm t c))

end
end IntervalSums.ServiceDP
