/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed formulations from pair sums of rational records

An algorithm for the Gram entries suffices. Neither enumerating the
underlying objects nor computing a nullspace basis is required to
write the equations. Each multiplier is the difference of two
nonnegative variables, and every new coefficient is a Gram entry,
its negative, zero or one.
-/
namespace IntervalSums.Signed.Gram
open Finset

variable {Ω L C D : Type} [Fintype Ω] [Fintype L]

section Span

noncomputable def combine (A : Ω → L → ℝ) : (Ω → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun p := table p A
  map_add' x y := by
    funext j
    simp [table,eval,add_mul,sum_add_distrib]
  map_smul' a p := by
    funext j
    simp [table,eval,mul_assoc,mul_sum]

omit [Fintype L] in
private theorem row_mem (A : Ω → L → ℝ) (i : Ω) :
    A i ∈ LinearMap.range (combine A) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0,?_⟩
  change table _ A = A i
  funext k
  simp [table,eval,ite_mul]

variable (A : Ω → L → ℝ) (G : L → L → ℚ)
    (hg : ∀ i j, (G i j : ℝ) = ∑ ω, A ω i * A ω j)

include hg

theorem range_eq :
    LinearMap.range (combine A) = LinearMap.range (combine (fun i j => (G i j : ℝ))) := by
  let B (i j : L) : ℝ := G i j
  have hb (i : L) : table (fun ω => A ω i) A = B i := funext fun j => (hg i j).symm
  apply le_antisymm
  · obtain ⟨r,hr⟩ := linear_rows (LinearMap.range (combine B))
    rintro _ ⟨p,rfl⟩
    refine subspace p _ A fun ω => (hr _).mpr ?_
    intro k
    let f (ξ : Ω) := ∑ j, A ξ j * r k j

    have hz (i : L) : table f A i = 0 := by
      have he := (hr _).mp (row_mem B i) k
      rw [← hb i,swap] at he
      refine Eq.trans ?_ he
      exact sum_congr rfl fun ξ _ => mul_comm (f ξ) (A ξ i)
    have hsq : ∑ ξ, f ξ * f ξ = 0 := by
      change eval f (fun ξ => ∑ j, A ξ j * r k j) = 0
      rw [← swap]
      exact sum_eq_zero fun j _ => by rw [hz,zero_mul]
    exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun ξ _ => mul_self_nonneg (f ξ))).mp hsq ω (mem_univ _))
  rintro _ ⟨p,rfl⟩
  exact subspace p _ B fun i => ⟨fun ω => A ω i,hb i⟩

theorem represent (v : L → ℝ) :
    (∃ p : Ω → ℝ, table p A = v) ↔
      ∃ q : L → ℝ, ∀ i, ∑ j, q j * (G j i : ℝ) = v i := by
  change v ∈ LinearMap.range (combine A) ↔ _
  rw [range_eq A G hg]
  exact exists_congr fun _ => funext_iff

end Span

omit [Fintype L] in
theorem cast_eq (A : Ω → L → ℚ) (G : L → L → ℚ)
    (hg : ∀ i j, G i j = ∑ ω, A ω i * A ω j) :
    ∀ i j, (G i j : ℝ) = ∑ ω, (A ω i : ℝ) * (A ω j : ℝ) := by
  intro i j
  rw [hg]
  push_cast
  rfl


abbrev Aux (C D : Type) := C ⊕ Fields C D ⊕ Fields C D

theorem card (C D : Type) [Fintype C] [Fintype D] :
    Fintype.card (Aux C D) = Fintype.card C +
      2 * (Fintype.card C + Fintype.card D + 1) := by
  simp [Aux,two_mul]

def equation : Fields (Aux C D) D → Option (Fields C D)
  | none => some none
  | some (.inl (.inl c)) => some (some (.inl c))
  | some (.inr d) => some (some (.inr d))
  | some (.inl (.inr _)) => none

def column : Fields C D → Fields (Aux C D) D
  | none => none
  | some (.inl c) => some (.inl (.inl c))
  | some (.inr d) => some (.inr d)

theorem equation_column (i : Fields C D) : equation (column i) = some i := by
  rcases i with _|(_|_) <;> rfl

variable [DecidableEq C] [DecidableEq D]
variable (G : Fields C D → Fields C D → ℚ)

def coefficients (i : Fields C D) : Fields (Aux C D) D → ℚ
  | none => if none = i then 1 else 0
  | some (.inl (.inl c)) => if some (.inl c) = i then 1 else 0
  | some (.inr d) => if some (.inr d) = i then 1 else 0
  | some (.inl (.inr (.inl j))) => - G j i
  | some (.inl (.inr (.inr j))) => G j i

def row (i j : Fields (Aux C D) D) : ℚ :=
  (equation i).elim 0 (fun k => coefficients G k j)

variable [Fintype C] [Fintype D]

noncomputable def signed (w : Aux C D → ℝ) (i : Fields C D) : ℝ :=
  w (.inr (.inl i)) - w (.inr (.inr i))

private theorem sum_coefficients (w : Aux C D → ℝ) (y : D → ℝ) (i : Fields C D) :
    (∑ j, pack 1 w y j * (coefficients G i j : ℝ)) =
      pack 1 (fun c => w (.inl c)) y i - ∑ j, signed w j * (G j i : ℝ) := by
  let f := pack 1 (fun c => w (.inl c)) y
  have he : (∑ j, f j * (if j = i then 1 else 0 : ℚ)) = f i := by
    simp [apply_ite]
  unfold signed
  rw [show pack 1 (fun c => w (.inl c)) y i = _ from he.symm]
  simp only [Fintype.sum_option,Fintype.sum_sum_type,f,pack,coefficients,
    Rat.cast_neg,mul_neg,sum_neg_distrib,sub_mul,sum_sub_distrib]
  abel

theorem equations (w : Aux C D → ℝ) (y : D → ℝ) :
    (∀ i, ∑ j, pack 1 w y j * (row G i j : ℝ) = 0) ↔
      ∀ i, ∑ j, signed w j * (G j i : ℝ) = pack 1 (fun c => w (.inl c)) y i := by
  constructor
  · intro h i
    have hc := h (column i)
    simp only [row,equation_column,Option.elim_some,sum_coefficients,sub_eq_zero] at hc
    exact hc.symm
  intro h i
  cases he : equation i with
  | none => simp [row,he]
  | some k =>
    simp only [row,he,Option.elim_some,sum_coefficients,h,sub_self]

noncomputable def split (w : C → ℝ) (q : Fields C D → ℝ) : Aux C D → ℝ :=
  Sum.elim w (Sum.elim (fun i => max (q i) 0) (fun i => max (-q i) 0))

omit [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D] in
theorem signed_split (w : C → ℝ) (q : Fields C D → ℝ) : signed (split w q) = q := by
  funext i
  change max (q i) 0 - max (-q i) 0 = q i
  rcases le_total 0 (q i) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]


omit [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D] in
theorem split_nonneg {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (q : Fields C D → ℝ) :
    ∀ c, 0 ≤ split w q c := by
  rintro (c|i|i)
  · exact hw c
  · exact le_max_right _ _
  · exact le_max_right _ _

section Lift

variable (M : Ω → C → ℝ) (Y : Ω → D → ℝ)

omit [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D] in
theorem table_pack (p : Ω → ℝ) :
    table p (fun ω => pack 1 (M ω) (Y ω)) =
      pack (∑ ω, p ω) (table p M) (table p Y) := by
  funext i
  rcases i with _|(_|_)
  · simp [table,eval,pack]
  · rfl
  · rfl

variable (B : Fields C D → Fields C D → ℚ)
    (hb : ∀ i j, (B i j : ℝ) =
      ∑ ω, pack 1 (M ω) (Y ω) i * pack 1 (M ω) (Y ω) j)
include hb

theorem formulation (y : D → ℝ) :
    projects M Y y ↔
      ∃ w : Aux C D → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w y j * (row B i j : ℝ) = 0 := by
  let A (ω : Ω) := pack 1 (M ω) (Y ω)
  constructor
  · rintro ⟨p,ht,hp,rfl⟩
    obtain ⟨q,hq⟩ := (represent A B hb (pack 1 (table p M) (table p Y))).mp
      ⟨p,(table_pack M Y p).trans (by rw [ht])⟩

    refine ⟨split (table p M) q,split_nonneg hp q,(equations B _ _).mpr ?_⟩
    rw [signed_split]
    exact hq
  rintro ⟨w,hw,he⟩
  have hq := (equations B w y).mp he
  obtain ⟨p,hp⟩ := (represent A B hb (pack 1 (fun c => w (.inl c)) y)).mpr ⟨_,hq⟩
  rw [table_pack M Y p] at hp
  refine ⟨p,congrFun hp none,fun c => ?_,funext fun d => congrFun hp (some (.inr d))⟩
  exact (show table p M c = w (.inl c) from congrFun hp (some (.inl c))).symm ▸ hw _

end Lift


/-- The compiler need only produce rational coordinate recognizers whose
real values agree with the intended fields on every legal object. -/
theorem formulation_rat (M : Ω → C → ℝ) (Y : Ω → D → ℝ)
    (F : Ω → Fields C D → ℚ)
    (hf : ∀ ω i, (F ω i : ℝ) = pack 1 (M ω) (Y ω) i)
    (B : Fields C D → Fields C D → ℚ)
    (hb : ∀ i j, B i j = ∑ ω, F ω i * F ω j) (y : D → ℝ) :
    projects M Y y ↔
      ∃ w : Aux C D → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w y j * (row B i j : ℝ) = 0 := by
  apply formulation M Y B _ y
  simpa only [hf] using cast_eq F B hb

end IntervalSums.Signed.Gram
