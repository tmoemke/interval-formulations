/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandTranscript

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cell names on the retained pivot paths

An assignment labels just the retained marks. Each mark lies in the
block of its cell, and distinct visible cells have disjoint blocks
and ordered physical positions. No extension to all marks is required.
Restriction forgets the other names, even if a cell is only partly
visible before or after restriction.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {Z C : Type}
    {K J H : Finset (Fin x.size)}

def restrictNames (sub : K ⊆ J) (v : x.kept J → Z) (i : x.kept K) : Z :=
  v ⟨i.val,x.kept_mono sub i.property⟩

/-- Optional additional conditions, for example consistency with a
fixed partial observation. Only closure under restriction is needed. -/
structure Admission (x : Requests) (Z : Type) where
  accept : ∀ K, (x.kept K → Z) → Prop
  down : ∀ {K J} (sub : K ⊆ J) (v : x.kept J → Z),
    accept J v → accept K (restrictNames sub v)

def unrestricted (x : Requests) (Z : Type) : Admission x Z where
  accept _ _ := True
  down _ _ _ := trivial

variable (G : Cells Z m d) (A : Admission x Z)

def contains (c : Z) (j : ℕ) := G.first c ≤ j ∧ j < G.first c + G.n c

def precedes (c e : Z) :=
  G.first c + G.n c ≤ G.first e ∧ ∀ u v, G.V c u ≤ G.V e v

def compatible (c e : Z) := c = e ∨ G.precedes c e ∨ G.precedes e c

def Descriptor (K : Finset (Fin x.size)) :=
  {v : x.kept K → Z //
    A.accept K v ∧
    (∀ i, G.contains (v i) (x.orderAt 0 i.val)) ∧
    ∀ i j, G.compatible (v i) (v j)}

instance [Fintype Z] (K : Finset (Fin x.size)) : Fintype (G.Descriptor A K) := by
  unfold Descriptor
  infer_instance

theorem descriptor_card [Fintype Z] (K : Finset (Fin x.size)) :
    Fintype.card (G.Descriptor A K) ≤ Fintype.card Z ^ (x.kept K).card := by
  unfold Descriptor
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  rw [Fintype.card_fun,Fintype.card_coe]

/-- It suffices to check separation of the coarse physical intervals
instead of comparing every possible raw value at a pair of cells. -/
def ofIntervals (v : x.kept K → Z) (ha : A.accept K v)
    (hpos : ∀ i, G.contains (v i) (x.orderAt 0 i.val))
    (lo hi : Z → ℝ)
    (hb : ∀ i y, lo (v i) ≤ G.V (v i) y ∧ G.V (v i) y ≤ hi (v i))
    (hd : ∀ i j, v i = v j ∨
      (G.first (v i) + G.n (v i) ≤ G.first (v j) ∧ hi (v i) ≤ lo (v j)) ∨
      (G.first (v j) + G.n (v j) ≤ G.first (v i) ∧ hi (v j) ≤ lo (v i))) :
    G.Descriptor A K := by
  refine ⟨v,ha,hpos,fun i j => ?_⟩
  rcases hd i j with h|⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h,fun y z => (hb i y).2.trans (h'.trans (hb j z).1)⟩)
  exact Or.inr (Or.inr ⟨h,fun y z => (hb j y).2.trans (h'.trans (hb i z).1)⟩)

def forget (sub : K ⊆ J) (v : G.Descriptor A J) : G.Descriptor A K :=
  ⟨restrictNames sub v.val,A.down sub _ v.property.1,
    fun i => v.property.2.1 ⟨i.val,x.kept_mono sub i.property⟩,
    fun i j => v.property.2.2 ⟨i.val,x.kept_mono sub i.property⟩
      ⟨j.val,x.kept_mono sub j.property⟩⟩

theorem forget_id (v : G.Descriptor A K) : G.forget A (Subset.refl _) v = v := rfl

theorem forget_comp (h : H ⊆ K) (k : K ⊆ J) (v : G.Descriptor A J) :
    G.forget A h (G.forget A k v) = G.forget A (Subset.trans h k) v := rfl

variable [Nonempty Z]

theorem descriptor_bound [Fintype Z] (F : Scale x m a b s) (hk : K.card ≤ s) :
    Fintype.card (G.Descriptor A K) ≤ Fintype.card Z ^ picks s b :=
  (G.descriptor_card A K).trans (Nat.pow_le_pow_right Fintype.card_pos
    (x.kept_bound K F.height hk F.pos F.enough))

/-- The arbitrary name outside the retained set has no effect on a
visible query. -/
def name (K : Finset (Fin x.size)) (v : G.Descriptor A K) (i : Fin x.size) : Z :=
  if h : i ∈ x.kept K then v.val ⟨i,h⟩ else Classical.arbitrary Z

theorem name_at (v : G.Descriptor A K) {i : Fin x.size} (hi : i ∈ x.kept K) :
    G.name A K v i = v.val ⟨i,hi⟩ := dif_pos hi

theorem name_forget (sub : K ⊆ J) (v : G.Descriptor A J) (i : Fin x.size)
    (hi : i ∈ x.kept K) : G.name A J v i = G.name A K (G.forget A sub v) i := by
  rw [G.name_at A v (x.kept_mono sub hi), G.name_at A _ hi]
  rfl

theorem name_contains (v : G.Descriptor A K) {i : Fin x.size} (hi : i ∈ x.kept K) :
    G.contains (G.name A K v i) (x.orderAt 0 i) := by
  rw [G.name_at A v hi]
  exact v.property.2.1 ⟨i,hi⟩

theorem names_compatible (v : G.Descriptor A K) {i j : Fin x.size}
    (hi : i ∈ x.kept K) (hj : j ∈ x.kept K) :
    G.compatible (G.name A K v i) (G.name A K v j) := by
  rw [G.name_at A v hi,G.name_at A v hj]
  exact v.property.2.2 _ _

theorem visible (s : ℕ) : G.Visible (G.name A) s := by
  intro K _ v i hi j hj hij
  rcases G.names_compatible A v hi hj with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  have hji := (G.name_contains A v hj).2.trans_le (h.1.trans (G.name_contains A v hi).1)
  exact (not_lt_of_ge hji.le hij).elim

/-- Once a cell appears in a descriptor, all retained marks in its
declared block have that name. This uses no information about the
unretained part of the block. -/
theorem name_iff (v : G.Descriptor A K) {i j : Fin x.size} {c : Z}
    (hi : i ∈ x.kept K) (hc : G.name A K v i = c) (hj : j ∈ x.kept K) :
    G.name A K v j = c ↔ G.contains c (x.orderAt 0 j) := by
  subst c
  constructor
  · intro h
    rw [← h]
    exact G.name_contains A v hj
  intro h
  have h' := G.name_contains A v hj
  rcases G.names_compatible A v hj hi with he|he|he
  · exact he
  · exact (not_lt_of_ge (he.1.trans h.1) h'.2).elim
  exact (not_lt_of_ge (he.1.trans h'.1) h.2).elim

section Rows
variable [Fintype Z] (L : Rows C x s b U (G.Descriptor A))

/-- Agreement is needed only for requests within the size budget. -/
def UsesForget : Prop :=
  ∀ {K J : Finset (Fin x.size)} (sub : K ⊆ J), J.card ≤ s →
    L.forget sub = G.forget A sub

omit [Nonempty Z] in
theorem coherent (h : G.UsesForget A L) : L.Coherent := by
  constructor
  · intro K hk v
    rw [h _ hk]
    exact G.forget_id A v
  intro H K J sub sub' hj v
  rw [h sub ((card_le_card sub').trans hj),h sub' hj,h _ hj]
  exact G.forget_comp A sub sub' v

theorem hforget (h : G.UsesForget A L) (sub : K ⊆ J) (hj : J.card ≤ s)
    (v : G.Descriptor A J) (i : Fin x.size) (hi : i ∈ x.kept K) :
    G.name A J v i = G.name A K (L.forget sub v) i := by
  rw [h sub hj]
  exact G.name_forget A sub v i hi

theorem local_of_forget {B : Type} [Fintype B] (α r : Z → B → ℝ)
    (h : G.UsesForget A L) : Local L (G.rules α r (G.name A)) :=
  G.local_rules α r (G.name A) L (G.hforget A L h)

end Rows

/-- The row equations and state balance suffice for the transcript
conclusion. All descriptor hypotheses follow by restriction of names. -/
theorem descriptor_transcript {B I T S : Type} [Fintype Z] [Fintype B] [Fintype I]
    [Fintype T] [DecidableEq S] {q : I → ℕ}
    (t : Seed U hU) (F : Scale x m a b s)
    (u : G.Descriptor A H) (z : Replies x.size (walks s b) U)
    (α r : Z → B → ℝ) (R : T → Rows C x s b U (G.Descriptor A))
    (h : ∀ j, G.UsesForget A (R j))
    (cuts : Multi.Thresholds x.leftOf q) (hh : H.card ≤ s)
    (hcap : H.card + 2 * Fintype.card I ≤ s)
    (sys : System S T) (i : S)
    (hb : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → Balanced R sys i (H ∪ K)) :
    let E := observe (s := s) (b := b) u z
    let Q := G.rules α r (G.name A)
    ∃ V : T → Law (Label q),
      (∀ j, moments (V j) = Multi.momentAt cuts
        (E.family (R j) t F Q (G.coherent A _ (h j)) (G.local_of_forget A _ α r (h j))
          (G.sorted α r _ (G.visible A s)) hh)) ∧
      (∀ j, (V j).avg (fun _ => 1) = observedMass (R j) t F Q u z hh) ∧
      ∀ f : Label q → ℝ, Conserved sys i (fun j => (V j).avg f) :=
  G.transcript t F u z α r (G.name A) (G.visible A s) R
    (fun j => G.coherent A _ (h j)) (fun j => G.hforget A _ (h j)) cuts hh hcap
    (fun _ => G.forget A subset_union_left)
    (fun _ hk j => h j _ (Observation.room hh hk)) sys i hb

end
end IntervalSums.Comparison.Pivot.Band.Cells
