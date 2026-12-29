/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutArcLP
public import IntervalSums.TheoremOneFormulation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Corollary 16. One LP for both score families

Use the expanded transition itself as the letter of the scalar instance.
The scalar formulation thus keeps the marginals needed to evaluate all
vector scores and the mean price. The scalar and vector weights, norms,
queries and accuracies are independent.
-/

namespace IntervalSums.CutJoint
open CutPaths CutGraph CutLocal CutCompose CutVector CutParameters Mixed
noncomputable section

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {V G S J Z A Y C I D E U : Type} {n h l B : ℕ}

/-- The scalar data specify the contributions, queries and addresses.
Legality comes from the graph on expanded transitions. A dummy letter
can carry zero contribution at the initial cut. -/
def scalar (F : Layered V U n) (forget : U → G)
    (W : Instance (n+1) G S J Z) : Instance (n+1) U V J Z where
  initial _ := True
  final _ := True
  transition j u e v := F.Usable j e ∧ F.src e = u ∧ F.dst e = v
  contribution j e := W.contribution j (forget e)
  nonneg j e := W.nonneg j (forget e)
  query := W.query
  addr := W.addr

theorem accepted (F : Layered V U n) (forget : U → G)
    (W : Instance (n+1) G S J Z) (x : Word (n+1) U) :
    (scalar F forget W).Accepted x ↔ F.Legal x := by
  constructor
  · rintro ⟨q,_,_,hp⟩
    refine ⟨(hp 0).1.2.1 rfl,fun j => (hp j).1.1,fun j => ?_,(hp _).1.2.2 rfl⟩
    exact (hp j.castSucc).2.2.trans (hp j.succ).2.1.symm
  · rintro ⟨hi,ha,hj,hf⟩
    let q := Fin.cases (motive := fun _ : Fin (n+2) => V) (F.src (x 0))
      (fun j => F.dst (x j))
    refine ⟨q,trivial,trivial,fun j => ⟨⟨ha j,fun h => h.symm ▸ hi,fun h => h.symm ▸ hf⟩,?_,?_⟩⟩
    · cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change F.src (x j.succ) = q j.castSucc.succ
        simp only [q, Fin.cases_succ, hj j]
    · simp [q]

theorem hull {X : Type} (F : Layered V U n) (forget : U → G)
    (W : Instance (n+1) G S J Z) (path : X → Word (n+1) U)
    (legal : ∀ p, F.Legal p ↔ ∃ x, path x = p) :
    jointHull (scalar F forget W) = convexHull ℝ (Set.range fun x =>
      (letters (path x), W.value (forget ∘ path x))) := by
  unfold jointHull
  congr 1
  ext z
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    obtain ⟨x,rfl⟩ := (legal p).mp ((accepted F forget W p).mp hp)
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨path x,(accepted _ _ _ _).mpr ((legal _).mpr ⟨x,rfl⟩)⟩,rfl⟩

def curry (U : Type) (n : ℕ) :
    ((Fin (n+1) × U) → ℝ) →ₗ[ℝ] (Fin (n+1) → U → ℝ) where
  toFun z j e := z (j,e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M : CutFormulation.Instance Y C I D A n h l} (P : Base M V G)
  [Fintype G] [Fintype C] [DecidableEq C] [Fintype I] [AddCommGroup E] [Module ℝ E]

def read (T : Tables C I) (μ : I → ℝ) (label : D → G → A) (orig : Fin (n+1) → G → E) :=
  (readout (B := B) M T μ label orig).comp (curry _ n)

theorem read_eq (T : Tables C I) (μ : I → ℝ)
    (label : D → G → A) (ha : ReadsArc M P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    (x : Expanded Y C n B) :
    read (M := M) T μ label orig (letters (transition M P.arc x)) =
      (e x.1,M.output T x,charge μ (M.bad T) x) := by
  have hh : curry _ n (letters (transition M P.arc x)) = marg M P.arc x := by
    funext j u
    change letters (transition M P.arc x) (j,u) = _
    by_cases hu : u = transition M P.arc x j
    · simp [letters, marg, hu]
    · simp [letters, marg, hu, Ne.symm hu]
  rw [read,LinearMap.comp_apply,hh]
  exact readout_eq M T μ P.arc label ha e orig he x

/-- A common degree for all scalar and vector instances. -/
def degree := Classical.choose TheoremOne.capped_formulation

def bound (r : Exponent) (n N : ℕ) (Q : ℝ) :=
  (2:ℝ)^(degree * (Q * Upper.cappedRate r n Q)) * (N:ℝ)^degree

/-- Matrix certificate for the scalar part before imposing the single
price bound and applying the linear readout. -/
def Matrix {n : ℕ} {U Z : Type} [Fintype U] [Fintype Z]
    (K : Set (((Fin n × U) → ℝ) × (Z → ℝ))) (size : ℝ) : Prop :=
  ∃ (L : Type) (_inst : Fintype L), (Fintype.card L : ℝ) ≤ size ∧
    ∃ row : Signed.Fields L (Signed.axes n U Z) → Signed.Fields L (Signed.axes n U Z) → ℝ,
      ∀ e v, (e,v) ∈ K ↔ ∃ w : L → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, Signed.pack 1 w (Sum.elim e v) j * row i j = 0

def size (n : ℕ) (V U J Z : Type) [Fintype V] [Fintype U] [Fintype J] [Fintype Z] :=
  n+1 + Fintype.card V + Fintype.card U + Fintype.card J + Fintype.card Z

variable [Fintype V] [Fintype J] [Nonempty J] [Fintype Z] {η : ℝ}

omit [Fintype G] in
theorem scalar_matrix [Fintype U] (F : Layered V U n) (forget : U → G)
    (W : Instance (n+1) G S J Z) (hn : 1 ≤ n) (ν : J → ℝ)
    (hν : ∀ j, 0 < ν j) (ht : ∑ j, ν j = 1) (r : Exponent)
    (hη : 0 < η) (h1 : η ≤ 1) :
    ∃ K, Matrix K (bound r (n+1) (size n V U J Z) (1/η)) ∧
      Approx (fun z => (W.addr z).index) ν r η (jointHull (scalar F forget W)) K := by
  have hQ : 1 ≤ 1/η := by rw [le_div_iff₀ hη, one_mul]; exact h1
  obtain ⟨L,hl,hb,row,K,ha,hk⟩ :=
    Classical.choose_spec TheoremOne.capped_formulation r (n+1) (size n V U J Z) (1/η) η
      V U J Z (scalar F forget W) hη h1 ν hν ht (by omega)
      (by unfold size; omega) (by unfold size; omega) (by unfold size; omega)
      (by unfold size; omega) (by unfold size; omega) le_rfl hQ
  exact ⟨K, ⟨L,hl,hb,row,hk⟩,ha⟩

variable [Fintype Y] [Nonempty I] [Fintype D]
    (W : Instance (n+1) G S J Z)

omit [Fintype V] [Fintype J] [Nonempty J] [Nonempty I] [Fintype D] [Fintype Z] in
theorem averaged (B : ℕ) (T : Tables C I) (μ : I → ℝ) (b : ℝ)
    (label : D → G → A) (ha : ReadsArc M P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y) :
    CutCompose.project (read (M := M) T μ label orig) b
      (jointHull (scalar (P.expand B) Prod.fst W)) =
    (budgetLift μ (M.bad (B := B) T) b).proj
      (fun x => ((e x.1,W.value (P.arc x.1)),M.output T x)) := by
  rw [hull _ _ _ _ (P.legal_iff B)]
  exact project_hull (fun x : Expanded Y C n B => e x.1) (fun x => W.value (P.arc x.1)) (M.output T)
    (fun x => letters (transition M P.arc x)) (read (M := M) T μ label orig) (M.bad T) μ b
    (read_eq (B := B) P T μ label ha e orig he)

omit [Fintype V] [Fintype J] [Nonempty J] [Nonempty I] [Fintype D] [Fintype Z] in
theorem passing (B : ℕ) (T : Tables C I) (μ : I → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (label : D → G → A) (ha : ReadsArc M P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y) :
    CutCompose.project (read (M := M) T μ label orig) b
      (jointHull (scalar (P.passing B T) Prod.fst W)) =
    (Lift.simplex (M.Passing B T)).proj
      (fun x => ((e x.val.1,W.value (P.arc x.val.1)),M.output T x.val)) := by
  rw [hull _ _ _ _ (P.passing_iff B T)]
  refine (project_hull (fun x : M.Passing B T => e x.val.1)
    (fun x => W.value (P.arc x.val.1)) (fun x => M.output T x.val)
    (fun x => letters (transition M P.arc x.val)) (read (M := M) T μ label orig)
    (fun x => M.bad T x.val) μ b (fun x => read_eq P T μ label ha e orig he x.val)).trans ?_
  ext z
  constructor
  · rintro ⟨π,hπ,hm⟩
    exact ⟨π,⟨hπ.nonneg,hπ.total,fun t => t.elim⟩,hm⟩
  · rintro ⟨π,hπ,hm⟩
    have hc (x : M.Passing B T) : charge μ (M.bad T) x.val = 0 := by
      simp [charge,x.property]
    refine ⟨π,⟨hπ.nonneg,hπ.total,fun _ => ?_⟩,hm⟩
    change ∑ x, π x * charge μ (M.bad T) x.val ≤ b
    simpa [hc] using hb

/-- The extra constraint on this matrix is just the mean-price bound in
CutCompose.project. All other output coordinates are linear. -/
def Combined (M : CutFormulation.Instance Y C I D A n h l)
    (P : Base M V G) (W : Instance (n+1) G S J Z) (e : Y → E) (orig : Fin (n+1) → G → E)
    (label : D → G → A) (ν : J → ℝ) (r : Exponent) (η : ℝ)
    (μ : I → ℝ) (p : Exponent) (ε : ℝ) (B : ℕ) (T : Tables C I) (b : ℝ) : Prop :=
  let H := convexHull ℝ (Set.range fun y => ((e y,W.value (P.arc y)),M.actual y))
  let a := fun z => (W.addr z).index
  let N := size n (V × State C (M.g n) B) (Edge G C (M.g n) B) J Z
  ∃ K : Set ((((Fin (n+1) × Edge G C (M.g n) B) → ℝ)) × (Z → ℝ)),
    Matrix K (bound r (n+1) N (1/η)) ∧
    let L := CutCompose.project (read (M := M) T μ label orig) b K
    JointCover a ν r η M.query μ p ε H L ∧ JointCover a ν r η M.query μ p ε L H

omit [Fintype Y] in
theorem combine (hn : 1 ≤ n) (ν : J → ℝ)
    (hν : ∀ j, 0 < ν j) (ht : ∑ j, ν j = 1) (r : Exponent)
    (hη : 0 < η) (h1 : η ≤ 1) (μ : I → ℝ) (p : Exponent) (ε : ℝ)
    (label : D → G → A) (e : Y → E) (orig : Fin (n+1) → G → E)
    (B : ℕ) (T : Tables C I) (b : ℝ)
    (F : Layered (V × State C (M.g n) B) (Edge G C (M.g n) B) n)
    (hv : Approx M.query μ p ε
      (convexHull ℝ (Set.range fun y => ((e y,W.value (P.arc y)),M.actual y)))
      (CutCompose.project (read (M := M) T μ label orig) b
        (jointHull (scalar F Prod.fst W)))) :
    Combined M P W e orig label ν r η μ p ε B T b := by
  obtain ⟨K,hK,hs⟩ := scalar_matrix F Prod.fst W hn ν hν ht r hη h1
  exact ⟨K,hK,CutCompose.compose _ _ hv hs⟩

variable (X : CutParameters.Data Y C I D A n) {ε : ℝ}

/-- The uniform branch includes p = ∞. The extra constraint is redundant
since each transition passes every test. -/
theorem joint_uniform (P : Base (X.build ε) V G) (hn : 1 ≤ n)
    (ν : J → ℝ) (hν : ∀ j, 0 < ν j) (ht : ∑ j, ν j = 1) (r : Exponent)
    (hη : 0 < η) (h1 : η ≤ 1)
    (μ : I → ℝ) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Exponent)
    (hε : 0 < ε) (he1 : ε ≤ 1)
    (label : D → G → A) (ha : ReadsArc (X.build ε) P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y) :
    let H := height (X.g n)
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) * (H + 1 : ℝ) * H ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
        Combined (X.build ε) P W e orig label ν r η μ p ε B T 0 := by
  obtain ⟨B,hB,T,htab,h⟩ := X.uniform (fun y => (e y,W.value (P.arc y))) hε he1
  refine ⟨B,hB,T,htab,combine P W hn ν hν ht r hη h1 μ p ε label e orig
    B T 0 (P.passing B T) ?_⟩
  rw [passing P W B T μ 0 le_rfl label ha e orig he]
  exact h μ hμ hs p

/-- Corollary 16 with the smaller of the two vector index bounds. The
matrix and its size follow from Theorem 1 on the chosen expanded graph. -/
theorem joint [Nonempty C] (P : Base (X.build ε) V G) (hn : 1 ≤ n)
    (ν : J → ℝ) (hν : ∀ j, 0 < ν j) (ht : ∑ j, ν j = 1) (r : Exponent)
    (hη : 0 < η) (h1 : η ≤ 1)
    (μ : I → ℝ) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Exponent)
    {q : ℕ} (hq : 0 < q) (hp : Anchor.AtMost q p) (hε : 0 < ε) (he1 : ε ≤ 1)
    (label : D → G → A) (ha : ReadsArc (X.build ε) P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y) :
    let H := height (X.g n)
    let R := rankBound (Fintype.card I) (Fintype.card C) H (resolution ε) q
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) * (min R ((H+1)*H) : ℕ) ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
        Combined (X.build ε) P W e orig label ν r η μ p ε B T ((ε/4)^q) := by
  intro H R
  let m := fun y => (e y,W.value (P.arc y))
  obtain ⟨B,hB,T,htab,h⟩ := X.best m hμ hs hq hp hε he1
  refine ⟨B,hB,T,htab,?_⟩
  by_cases hr : R ≤ (H+1)*H
  · rw [if_pos hr] at h
    apply combine P W hn ν hν ht r hη h1 μ p ε label e orig B T _ (P.expand B)
    rw [averaged P W B T μ _ label ha e orig he]
    exact h
  · rw [if_neg hr] at h
    apply combine P W hn ν hν ht r hη h1 μ p ε label e orig B T _ (P.passing B T)
    rw [passing P W B T μ _ (by positivity) label ha e orig he]
    exact h

end
end IntervalSums.CutJoint
