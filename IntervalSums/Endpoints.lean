/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TheoremTwo

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transplanting a binary instance to prescribed cuts

The selected positions are the first positions after the selected cuts.
Unused positions are fixed to zero by equations in the lift. Exact letter
marginals make this operation commute with two-sided approximation.
-/
namespace IntervalSums.Lower.Endpoints
open Finset Classical Mixed
noncomputable section

variable {l n : ℕ} {D V I : Type} (f : Fin (l+1) ↪o Fin (n+1))

def keep (i : Fin l) : Fin n :=
  ⟨(f i.castSucc).val, by
    have h : f i.castSucc < f i.succ := f.strictMono Fin.castSucc_lt_succ
    have h' := (f i.succ).isLt
    omega⟩

theorem keep_inj : Function.Injective (keep f) := by
  intro i j h
  have he : f i.castSucc = f j.castSucc := Fin.ext (congrArg (@Fin.val n) h)
  exact Fin.ext (congrArg (@Fin.val (l+1)) (f.injective he))

def query (q : Query l) : Query n := ⟨f q.a,f q.b,f.strictMono q.lt,q.scale,q.pos⟩

def binary {m : ℕ} (q : D → Query m) : Instance m Bool Unit D D where
  initial := fun _ => True
  final := fun _ => True
  transition := fun _ _ _ _ => True
  contribution := fun _ a => if a then 1 else 0
  nonneg := by intros; split <;> simp
  query := q
  addr d := ⟨d,(q d).b,(q d).lt.le,le_rfl,firstScore⟩

theorem accepts {m : ℕ} (q : D → Query m) (x : Word m Bool) : (binary q).Accepted x :=
  ⟨fun _ => (),trivial,trivial,fun _ => trivial⟩

def trim (x : Word n Bool) : Word l Bool := x ∘ keep f
def pad (x : Word l Bool) : Word n Bool := Function.extend (keep f) x (fun _ => false)

def zero (e : Indicators n) := ∀ i, i ∉ Set.range (keep f) → e (i,true) = 0

def project (e : Indicators n) : Indicators l := fun j => e (keep f j.1,j.2)

theorem pad_zero (x : Word l Bool) : zero f (letters (pad f x)) := by
  intro i hi
  simp [letters,pad,Function.extend,show ¬ ∃ j, keep f j = i from hi]

theorem trim_pad (x : Word l Bool) : trim f (pad f x) = x :=
  funext fun i => (keep_inj f).extend_apply x (fun _ => false) i

variable (q : D → Query l)

/-- All cuts that separate the retained positions in the same way
have the same rank on the zero face. -/
theorem rank_at (q' : D → Query n) (w : Word n Bool) (hw : zero f (letters w))
    (j : Fin (l+1)) (j' : Fin (n+1))
    (hcut : ∀ i : Fin l, (keep f i).val < j'.val ↔ i.val < j.val) :
    (binary q').rank w j' = (binary q).rank (trim f w) j := by
  unfold Instance.rank
  let s := univ.image (keep f)
  rw [← sum_subset (subset_univ s) (by
    intro i _ hi
    have hn : i ∉ Set.range (keep f) := by simpa [s,Set.mem_range] using hi
    have hh := hw i hn
    have hf : w i = false := by cases he : w i <;> simp_all [letters]
    simp [binary,hf])]
  unfold s
  rw [sum_image (keep_inj f).injOn]
  exact sum_congr rfl fun i _ => by
    simp [binary,hcut,trim]

theorem rank (w : Word n Bool) (hw : zero f (letters w)) (j : Fin (l+1)) :
    (binary (query f ∘ q)).rank w (f j) = (binary q).rank (trim f w) j := by
  apply rank_at f q _ w hw j
  intro i
  exact show f i.castSucc < f j ↔ i.castSucc < j from f.lt_iff_lt

theorem value (w : Word n Bool) (hw : zero f (letters w)) :
    (binary (query f ∘ q)).value w = (binary q).value (trim f w) := by
  funext d
  change answer (q d).scale
    ((binary (query f ∘ q)).rank w (f (q d).a))
    ((binary (query f ∘ q)).rank w (f (q d).b)) = _
  rw [rank f q w hw,rank f q w hw]
  rfl

abbrev Point (n : ℕ) (D : Type) := Indicators n × (D → ℝ)

def slice (P : Set (Point n D)) : Set (Point l D) :=
  {z | ∃ e, (e,z.2) ∈ P ∧ zero f e ∧ project f e = z.1}

theorem mix_zero {x y : Indicators n} (hx : zero f x) (hy : zero f y) (a b : ℝ) :
    zero f (a • x + b • y) := by
  intro i hi
  simp [hx i hi,hy i hi]

theorem slice_convex {P : Set (Point n D)} (h : Convex ℝ P) : Convex ℝ (slice f P) := by
  rintro ⟨_,u⟩ ⟨e,he,hx,he'⟩ ⟨_,v⟩ ⟨g,hg,hy,hg'⟩ a b ha hb hab
  dsimp only at he' hg'
  subst_vars
  exact ⟨_,h he hg ha hb hab,mix_zero f hx hy a b,rfl⟩

theorem lift_word_of_value (q' : D → Query n)
    (hv : ∀ w, zero f (letters w) → (binary q').value w = (binary q).value (trim f w)) :
    jointHull (binary q) ⊆ slice f (jointHull (binary q')) := by
  apply convexHull_min _ (slice_convex f (convex_convexHull ℝ _))
  rintro _ ⟨x,rfl⟩
  let y := pad f x.1
  have hz : zero f (letters y) := pad_zero f x.1
  have he := hv y hz
  rw [show trim f y = x.val from trim_pad f x.val] at he
  refine ⟨letters y,?_,hz,?_⟩
  · exact subset_convexHull ℝ _ ⟨⟨y,accepts _ _⟩,Prod.ext rfl he⟩
  · exact congrArg letters (trim_pad f x.val)

/-- The zero marginal equations expose a face of the joint hull. -/
theorem trim_word_of_value (q' : D → Query n)
    (hv : ∀ w, zero f (letters w) → (binary q').value w = (binary q).value (trim f w)) :
    slice f (jointHull (binary q')) ⊆ jointHull (binary q) := by
  let K : Set (Point n D) := {z | (∀ i, 0 ≤ z.1 (i,true)) ∧
    (zero f z.1 → (project f z.1,z.2) ∈ jointHull (binary q))}
  have hc : Convex ℝ K := by
    rintro x ⟨hx,px⟩ y ⟨hy,py⟩ a b ha hb hab
    rcases ha.eq_or_lt with he|ha
    · subst a
      rw [zero_add] at hab
      simpa [hab] using (show y ∈ K from ⟨hy,py⟩)
    rcases hb.eq_or_lt with he|hb
    · subst b
      rw [add_zero] at hab
      simpa [hab] using (show x ∈ K from ⟨hx,px⟩)
    refine ⟨fun i => add_nonneg (mul_nonneg ha.le (hx i)) (mul_nonneg hb.le (hy i)),?_⟩
    intro hz
    have hz' (i) (hi : i ∉ Set.range (keep f)) :
        a * x.1 (i,true) + b * y.1 (i,true) = 0 := hz i hi
    have h₁ : zero f x.1 := by
      intro i hi
      apply le_antisymm _ (hx i)
      exact nonpos_of_mul_nonpos_right
        ((le_add_of_nonneg_right (mul_nonneg hb.le (hy i))).trans_eq (hz' i hi)) ha
    have h₂ : zero f y.1 := by
      intro i hi
      apply le_antisymm _ (hy i)
      exact nonpos_of_mul_nonpos_right
        ((le_add_of_nonneg_left (mul_nonneg ha.le (hx i))).trans_eq (hz' i hi)) hb
    exact (convex_convexHull ℝ _ ) (px h₁) (py h₂) ha.le hb.le hab
  have hp : jointHull (binary q') ⊆ K := by
    apply convexHull_min _ hc
    rintro _ ⟨x,rfl⟩
    refine ⟨fun i => by simp [features,letters]; split <;> simp,?_⟩
    intro hz
    exact subset_convexHull ℝ _ ⟨⟨trim f x.1,accepts _ _⟩,Prod.ext rfl (hv x.1 hz).symm⟩
  rintro ⟨e,z⟩ ⟨a,ha,hz,rfl⟩
  exact (hp ha).2 hz

theorem lift_word :
    jointHull (binary q) ⊆ slice f (jointHull (binary (query f ∘ q))) :=
  lift_word_of_value f q _ (value f q)

theorem trim_word :
    slice f (jointHull (binary (query f ∘ q))) ⊆ jointHull (binary q) :=
  trim_word_of_value f q _ (value f q)

variable [Add V] [SMul ℝ V]

def restrict (L : Formulation V I (Point n D)) : Formulation V I (Point l D) where
  equations := {v | v ∈ L.equations ∧ zero f (L.report v).1}
  domain := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b hab
    refine ⟨L.domain x hx y hy a b hab,?_⟩
    rw [L.proj _ _ _ _ hab]
    exact mix_zero f hx' hy' a b
  slack := L.slack
  affine := L.affine
  report v := (project f (L.report v).1,(L.report v).2)
  proj := by intros x y a b hab; rw [L.proj _ _ _ _ hab]; rfl

theorem restrict_image (L : Formulation V I (Point n D)) :
    (restrict f L).image = slice f L.image := by
  ext ⟨e,z⟩
  constructor
  · rintro ⟨v,⟨⟨hv,hz⟩,hs⟩,he⟩
    have hv' := congrArg Prod.snd he
    exact ⟨_, ⟨v,⟨hv,hs⟩,Prod.ext rfl hv'⟩,hz,congrArg Prod.fst he⟩
  · rintro ⟨a,⟨v,hv,he⟩,hz,ha⟩
    change L.report v = (a,z) at he
    exact ⟨v,⟨⟨hv.1,by simpa only [he] using hz⟩,hv.2⟩,by simp [restrict,he,ha]⟩

variable [Fintype D] [Nonempty D] {μ : D → ℝ} {p : Exponent} {ε : ℝ}

theorem slice_covers {P R : Set (Point n D)} (h : Covers id μ p ε P R) :
    Covers id μ p ε (slice f P) (slice f R) := by
  rintro e z ⟨a,ha,hz,he⟩
  obtain ⟨z',hz',err⟩ := h _ _ ha
  exact ⟨z',⟨a,hz',hz,he⟩,err⟩

/-- A common embedding of the retained bits suffices. Separate queries
may choose different representatives of the same cut. -/
theorem transfer_of_value (q' : D → Query n)
    (hv : ∀ w, zero f (letters w) → (binary q').value w = (binary q).value (trim f w))
    (L : Formulation V I (Point n D))
    (h : Approx id μ p ε (jointHull (binary q')) L.image) :
    Approx id μ p ε (jointHull (binary q)) (restrict f L).image := by
  rw [restrict_image, Set.Subset.antisymm
    (lift_word_of_value f q q' hv) (trim_word_of_value f q q' hv)]
  exact ⟨slice_covers f h.1,slice_covers f h.2⟩

theorem transfer (L : Formulation V I (Point n D))
    (h : Approx id μ p ε (jointHull (binary (query f ∘ q))) L.image) :
    Approx id μ p ε (jointHull (binary q)) (restrict f L).image := by
  exact transfer_of_value f q _ (value f q) L h

end
end IntervalSums.Lower.Endpoints
