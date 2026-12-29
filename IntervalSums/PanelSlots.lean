/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared keys in bounded raw panels

A family of slots may refer to a key several times. Charge the budget
only for the image, and push assignments on that image to the slots.
An arbitrary map of smaller slots to larger slots gives a marginal if
it preserves keys. In particular two sides of an edge can carry different
local slots and need only agree on the entries for their shared keys.
-/
namespace IntervalSums.Labels.Multi.Panel
open Finset Classical Experiment Flow
noncomputable section

variable {Q A R S T : Type} {b c : ℕ} {ord : Q → Q → Prop} {read : Q → A → ℝ}
    {w : Panel Q A b → ℝ} {w' : Panel Q A c → ℝ}

section Finite
variable [Fintype R] [Fintype S] [Fintype T]

def keys (f : R → Q) : Finset Q := univ.image f

theorem mem_keys (f : R → Q) (i : R) : f i ∈ keys f :=
  mem_image_of_mem f (mem_univ i)

/-- Read each slot from the corresponding key, duplicating names as necessary. -/
def names (f : R → Q) (z : keys f → A) (i : R) : A := z ⟨f i,mem_keys f i⟩

theorem names_injective (f : R → Q) : Function.Injective (names (A := A) f) := by
  intro z y e
  funext k
  obtain ⟨p,hp⟩ := k
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact congrFun e i

variable [Fintype A]

def mass (w : Panel Q A b → ℝ) (f : R → Q) : (R → A) → ℝ :=
  push (names f) (fun z => w (encode b (keys f) z))

theorem mass_test (w : Panel Q A b → ℝ) (f : R → Q) (g : (R → A) → ℝ) :
    ∑ y, mass w f y * g y = ∑ z, w (encode b (keys f) z) * g (names f z) :=
  push_test _ _ _

theorem mass_names (w : Panel Q A b → ℝ) (f : R → Q) (z : keys f → A) :
    mass w f (names f z) = w (encode b (keys f) z) := by
  unfold mass push
  rw [sum_eq_single z]
  · intro y hy hne
    exact (hne (names_injective f (mem_filter.mp hy).2)).elim
  · simp

theorem mass_witness {f : R → Q} {y : R → A} (hy : mass w f y ≠ 0) :
    ∃ z, names f z = y := by
  by_contra hn
  apply hy
  exact sum_eq_zero fun z hz => (hn ⟨z,(mem_filter.mp hz).2⟩).elim

theorem mass_same {f : R → Q} {y : R → A} (hy : mass w f y ≠ 0)
    {i j : R} (e : f i = f j) : y i = y j := by
  obtain ⟨z,rfl⟩ := mass_witness hy
  exact congrArg z (Subtype.ext e)

theorem truth_mass (v : Q → A) {f : R → Q} (hf : (keys f).card ≤ b) (y : R → A) :
    mass (truth b v) f y = if v ∘ f = y then 1 else 0 := by
  have e := truth_test v hf (fun z => if names f z = y then 1 else 0)
  simpa [mass,push,mul_ite,← sum_filter,names,Function.comp_def] using! e

theorem Legal.mass_nonneg (h : Legal ord read w) (f : R → Q) (y : R → A) :
    0 ≤ mass w f y :=
  sum_nonneg fun _ _ => h.nonneg _

theorem Legal.mass_total (h : Legal ord read w) {f : R → Q} (hf : (keys f).card ≤ b) :
    ∑ y, mass w f y = w (encode b ∅ (fun i => False.elim (notMem_empty _ i.property))) :=
  (push_total _ _).trans (h.total hf)

theorem Legal.mass_ordered (h : Legal ord read w) {f : R → Q} (hf : (keys f).card ≤ b)
    {y : R → A} (hy : 0 < mass w f y) {i j : R} (e : ord (f i) (f j)) :
    read (f i) (y i) ≤ read (f j) (y j) := by
  obtain ⟨z,rfl⟩ := mass_witness hy.ne'
  rw [mass_names] at hy
  have hz : 0 < w (encode b (keys f) z) * 1 := by simpa using hy
  have ho := h.good.ordered (keys f) hf z hz (f i) (mem_keys f i) (f j) (mem_keys f j) e
  simp only [raw,rawValue,dif_pos (mem_keys f i),dif_pos (mem_keys f j)] at ho
  exact ho

theorem keys_subset {f : R → Q} {g : S → Q} (r : S → R) (e : ∀ i, g i = f (r i)) :
    keys g ⊆ keys f := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  rw [e]
  exact mem_keys f _

/-- No injectivity of the change of slots is required. -/
theorem Legal.project_test (h : Legal ord read w) {f : R → Q} (hf : (keys f).card ≤ b)
    {g : S → Q} (r : S → R) (e : ∀ i, g i = f (r i)) (t : (S → A) → ℝ) :
    ∑ y, mass w f y * t (y ∘ r) = ∑ z, mass w g z * t z := by
  rw [mass_test w f (fun y => t (y ∘ r)),mass_test w g t,
      h.test (keys_subset r e) hf (fun z => t (names g z))]
  refine sum_congr rfl fun z _ => congrArg (fun y => w (encode b (keys f) z) * t y) ?_
  funext i
  exact congrArg z (Subtype.ext (e i).symm)

theorem Legal.project (h : Legal ord read w) {f : R → Q} (hf : (keys f).card ≤ b)
    {g : S → Q} (r : S → R) (e : ∀ i, g i = f (r i)) :
    push (fun y => y ∘ r) (mass w f) = mass w g := by
  funext z
  have he := h.project_test hf r e (fun v => if v = z then 1 else 0)
  simpa [push,mul_ite,← sum_filter] using he

/-- Two local tables may have different budgets. Equality of entries on
the common image suffices for agreement of the induced laws. -/
theorem Legal.common_of_eq {ord' : Q → Q → Prop} {read' : Q → A → ℝ}
    (h : Legal ord read w) (h' : Legal ord' read' w')
    {f : R → Q} {g : S → Q} (hf : (keys f).card ≤ b) (hg : (keys g).card ≤ c)
    (r : T → R) (s : T → S) (e : ∀ i, f (r i) = g (s i))
    (hw : ∀ z, w (encode b (keys (f ∘ r)) z) = w' (encode c (keys (f ∘ r)) z)) :
    push (fun y => y ∘ r) (mass w f) = push (fun y => y ∘ s) (mass w' g) := by
  rw [h.project hf (g := f ∘ r) r (fun _ => rfl),h'.project hg (g := f ∘ r) s e]
  unfold mass
  rw [show (fun z => w (encode b (keys (f ∘ r)) z)) =
      (fun z => w' (encode c (keys (f ∘ r)) z)) from funext hw]

theorem Legal.common (h : Legal ord read w) {f : R → Q} {g : S → Q}
    (hf : (keys f).card ≤ b) (hg : (keys g).card ≤ b)
    (r : T → R) (s : T → S) (e : ∀ i, f (r i) = g (s i)) :
    push (fun y => y ∘ r) (mass w f) = push (fun y => y ∘ s) (mass w g) :=
  h.common_of_eq h hf hg r s e (fun _ => rfl)

/-- The marginal on a set of keys is independent of which occurrence
of each key is used to read its name. -/
theorem Legal.by_keys (h : Legal ord read w) {f : R → Q} (hf : (keys f).card ≤ b)
    {K : Finset Q} (r : K → R) (e : ∀ i, f (r i) = i.val) :
    push (fun y => y ∘ r) (mass w f) = fun z => w (encode b K z) := by
  have sub : K ⊆ keys f := by
    intro p hp
    exact mem_image.mpr ⟨r ⟨p,hp⟩,mem_univ _,e ⟨p,hp⟩⟩
  have he (z : keys f → A) : names f z ∘ r = rawRestrict sub z := by
    funext i
    exact congrArg z (Subtype.ext (e i))
  funext z
  have eq := mass_test w f (fun y => if y ∘ r = z then 1 else 0)
  simp only [he,mul_ite,mul_one,mul_zero,← sum_filter] at eq
  exact eq.trans (h.marginals sub ((card_le_card sub).trans hf) hf z)

omit [Fintype A] in
theorem has_slot {f : R → Q} {K : Finset Q} (sub : K ⊆ keys f) (i : K) :
    ∃ j, f j = i.val := by
  obtain ⟨j,_,hj⟩ := mem_image.mp (sub i.property)
  exact ⟨j,hj⟩

def pick {f : R → Q} {K : Finset Q} (sub : K ⊆ keys f) (i : K) : R :=
  (has_slot sub i).choose

theorem Legal.shared_keys (h : Legal ord read w) {f : R → Q} {g : S → Q}
    (hf : (keys f).card ≤ b) (hg : (keys g).card ≤ b)
    {K : Finset Q} (sf : K ⊆ keys f) (sg : K ⊆ keys g) :
    push (fun y => y ∘ pick sf) (mass w f) = push (fun y => y ∘ pick sg) (mass w g) :=
  h.common hf hg _ _ (fun i => (has_slot sf i).choose_spec.trans (has_slot sg i).choose_spec.symm)

open Comparison.Pivot in
/-- To conserve an edge test, impose balance only for assignments on its
distinct keys. Tuple budgets and the other slots may vary with the tuple. -/
theorem balance {I J : Type} [DecidableEq I] [Fintype J] {G : System I J} {i : I}
    {L : J → Type} [∀ j, Fintype (L j)] {d : J → ℕ}
    {o : J → Q → Q → Prop} {v : J → Q → A → ℝ}
    (W : ∀ j, Panel Q A (d j) → ℝ) (h : ∀ j, Legal (o j) (v j) (W j))
    (f : R → Q) (g : ∀ j, L j → Q) (r : ∀ j, R → L j)
    (cap : ∀ j, (keys (g j)).card ≤ d j) (e : ∀ j k, f k = g j (r j k))
    (hc : ∀ z, Conserved G i (fun j => W j (encode (d j) (keys f) z)))
    (t : (R → A) → ℝ) :
    Conserved G i (fun j => ∑ y, mass (W j) (g j) y * t (y ∘ r j)) := by
  have eq (j : J) : ∑ y, mass (W j) (g j) y * t (y ∘ r j) =
      ∑ z, W j (encode (d j) (keys f) z) * t (names f z) :=
    ((h j).project_test (cap j) (r j) (e j) t).trans (mass_test _ _ _)
  simp_rw [eq]
  exact combine (fun z j => W j (encode (d j) (keys f) z)) (fun z => t (names f z)) hc

end Finite

section Requests
def request (f : R → Q) (K : Finset R) (i : K) : Q := f i.val

theorem keys_request (f : R → Q) (K : Finset R) :
    keys (request f K) = K.image f := by
  ext p
  simp [keys,request]

variable [Fintype A]

def requestMass (w : Panel Q A b → ℝ) (f : R → Q) (K : Finset R) : (K → A) → ℝ :=
  mass w (request f K)

theorem Legal.request_project (h : Legal ord read w) (f : R → Q)
    {K J : Finset R} (sub : K ⊆ J) (hj : (J.image f).card ≤ b) :
    push (rawRestrict sub) (requestMass w f J) = requestMass w f K := by
  rw [← keys_request] at hj
  convert h.project hj (g := request f K) (fun i => ⟨i.val,sub i.property⟩) (fun _ => rfl) using 2 <;> rfl

theorem Legal.request_common (h : Legal ord read w) (f g : R → Q) {K I J : Finset R}
    (si : K ⊆ I) (sj : K ⊆ J) (hi : (I.image f).card ≤ b) (hj : (J.image g).card ≤ b)
    (e : ∀ i ∈ K, f i = g i) :
    push (rawRestrict si) (requestMass w f I) = push (rawRestrict sj) (requestMass w g J) := by
  rw [h.request_project f si hi,h.request_project g sj hj]
  exact congrArg (mass w) (show request f K = request g K from funext fun i => e i.val i.property)

/-- Local panels on slots can use a separate budget. Their weights are
induced by the original panel, without any new variables. -/
def reindex (w : Panel Q A b → ℝ) (f : R → Q) (c : ℕ) (u : Panel R A c) : ℝ :=
  match u with
  | none => 0
  | some v => requestMass w f v.1.val v.2

theorem reindex_encode (w : Panel Q A b → ℝ) (f : R → Q) {K : Finset R}
    (hk : K.card ≤ c) (z : K → A) :
    reindex w f c (encode c K z) = requestMass w f K z := by
  simp only [encode,dif_pos hk,reindex]

theorem Legal.reindex (h : Legal ord read w) (f : R → Q)
    (cap : ∀ K : Finset R, K.card ≤ c → (K.image f).card ≤ b) :
    Legal (fun i j => ord (f i) (f j)) (fun i => read (f i)) (Panel.reindex w f c) where
  nonneg := by
    intro u
    unfold Panel at u
    cases u with
    | none => exact le_rfl
    | some v => exact h.mass_nonneg _ _
  zero := rfl
  delete := by
    intro J hj p _ y
    have hk := (card_le_card (erase_subset p J)).trans hj
    simp_rw [reindex_encode w f hj,reindex_encode w f hk]
    exact congrFun (h.request_project f (erase_subset p J) (cap J hj)) y
  forbidden := by
    intro i j ho hk z hlt
    rw [reindex_encode w f hk]
    have hb := cap _ hk
    rw [← keys_request] at hb
    exact le_antisymm (le_of_not_gt fun hz => (not_lt_of_ge
      (h.mass_ordered hb (y := z) hz (i := ⟨i,by simp⟩) (j := ⟨j,by simp⟩) ho)) hlt)
      (h.mass_nonneg _ _)

theorem Legal.reindex_same (h : Legal ord read w) (f : R → Q) :
    Legal (fun i j => ord (f i) (f j)) (fun i => read (f i)) (Panel.reindex w f b) :=
  h.reindex f (fun _ hk => card_image_le.trans hk)

theorem reindex_truth (v : Q → A) (f : R → Q)
    (cap : ∀ K : Finset R, K.card ≤ c → (K.image f).card ≤ b) :
    reindex (truth b v) f c = truth c (v ∘ f) := by
  funext u
  unfold Panel at u
  rcases u with _ | ⟨⟨K,hk⟩,z⟩
  · rfl
  have hb := cap _ hk
  rw [← keys_request] at hb
  change mass (truth b v) (request f K) z = if z = v ∘ request f K then 1 else 0
  simp only [truth_mass v hb,eq_comm]

end Requests
end
end IntervalSums.Labels.Multi.Panel
