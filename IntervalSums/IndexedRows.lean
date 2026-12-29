/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TerminalLabels
public import IntervalSums.BandSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite index for the equations of one source

A single extra entry of mass zero represents every out-of-budget
request. The valid indices are exactly the records used for counting.
All equations refer to original slots, before the objective specifies
any adaptive queries.
-/
namespace IntervalSums.Comparison.Pivot.Band.Indexed
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Classical
noncomputable section

abbrev Index (x : Requests) (s b U : ℕ) (D : Finset (Fin x.size) → Type) :=
  Option (Σ K : {K : Finset (Fin x.size) // K.card ≤ s},
    D K.val × ↥(visible x s b U K.val))

variable {m d U a b s : ℕ} {x : Requests} {C : Type}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {K J : Finset (Fin x.size)}

abbrev Projection (x : Requests) (D : Finset (Fin x.size) → Type) :=
  ∀ {K J : Finset (Fin x.size)}, K ⊆ J → D J → D K

def pack (s b U : ℕ) (K : Finset (Fin x.size)) (u : D K)
    (r : Budget.Entry x.size (walks s b) (steps U)) : Index x s b U D :=
  if hk : K.card ≤ s then
    if hr : r ∈ visible x s b U K then some ⟨⟨K,hk⟩,u,⟨r,hr⟩⟩ else none
  else none

variable (π : Projection x D) (w : Index x s b U D → ℝ)

structure Identities : Prop where
  zero : w none = 0
  refine : ∀ K : Finset (Fin x.size), K.card ≤ s → ∀ u : D K, ∀ r ∈ visible x s b U K,
    ∀ i, r i = none → ∀ q, (∀ a, Function.update r i (some (q,a)) ∈ visible x s b U K) →
      ∑ a, w (pack s b U K u (Function.update r i (some (q,a)))) = w (pack s b U K u r)
  drop : ∀ {K J} (sub : K ⊆ J), J.card ≤ s → ∀ u : D K, ∀ r ∈ visible x s b U K,
    (∑ v with π sub v = u, w (pack s b U J v r)) = w (pack s b U K u r)

structure Equations : Prop where
  nonneg : ∀ c, 0 ≤ w c
  linear : Identities π w

def rows (h : Equations π w) : Rows (Index x s b U D) x s b U D where
  W := {
    mass := w
    nonneg := h.nonneg
    legal := fun c {A} next => ∃ _ft : Fintype A, ∑ a, w (next a) = w c
    marginal := by
      rintro c A inst next ⟨ft,he⟩
      cases Subsingleton.elim inst ft
      exact he }
  zero := none
  hz := h.linear.zero
  forget := π
  entry := pack s b U
  legal := by
    intro K hk u r hr i hi q hq
    exact ⟨inferInstance,h.linear.refine K hk u r hr i hi q hq⟩
  drop := fun sub hj u r hr h' => h.linear.drop sub hj u r (mem_filter.mpr ⟨hr,h'⟩)

theorem zero_equations (s b U : ℕ) : Equations π (fun _ : Index x s b U D => 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro c
    exact le_rfl
  · rfl
  · intros
    simp
  · intros
    simp

def base (s b U : ℕ) := rows π _ (zero_equations π s b U)

variable (L : Rows C x s b U D)

def compress : Index x s b U D → ℝ
  | none => 0
  | some ⟨K,u,r⟩ => L.W.mass (L.entry K.val u r.val)

theorem compress_pack (hk : K.card ≤ s) (u : D K) {r} (hr : r ∈ visible x s b U K) :
    compress L (pack s b U K u r) = L.W.mass (L.entry K u r) := by
  simp [pack,hk,hr,compress]

theorem increase (sub : K ⊆ J) : visible x s b U K ⊆ visible x s b U J := by
  intro r hr
  obtain ⟨hr,hs⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨hr,fun i hi => hs i (fun hk => hi ?_)⟩
  simpa only [viewSlots,mem_product,mem_univ,and_true] using
    x.kept_mono sub (show i.1.1 ∈ x.kept K from by simpa [viewSlots] using hk)

theorem equations (hf : ∀ {K J : Finset (Fin x.size)} (sub : K ⊆ J), J.card ≤ s →
    L.forget sub = π sub) : Equations π (compress L) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|⟨K,u,r⟩)
    · exact le_rfl
    exact L.W.nonneg _
  · rfl
  · intro K hk u r hr i hi q hq
    rw [compress_pack L hk u hr]
    refine Eq.trans (sum_congr rfl fun a _ => compress_pack L hk u (hq a)) ?_
    exact L.W.marginal _ _ (L.legal K hk u r hr i hi q hq)
  · intro K J sub hj u r hr
    rw [compress_pack L ((card_le_card sub).trans hj) u hr,← hf sub hj]
    refine Eq.trans (sum_congr rfl fun v _ => compress_pack L hj v (increase sub hr)) ?_
    exact L.drop sub hj u r (mem_filter.mp hr).1 (mem_filter.mp hr).2


/-- The code and the deletion maps are common to all nonnegative sections. -/
theorem hasRows {Z B : Type} [Fintype Z] [Nonempty Z] [Fintype B]
    (G : Cells Z m d) (A : Cells.Admission x Z) (α r : Z → B → ℝ)
    (H : Finset (Fin x.size)) {v : Index x s b U (G.Descriptor A) → ℝ}
    (h : Equations (G.forget A) v) :
    Observation.HasRows (base (G.forget A) s b U) (G.rules α r (G.name A)) H v := by
  let L' := rows (G.forget A) v h
  have hf : G.UsesForget A L' := fun _ _ => rfl
  exact ⟨h.linear.zero,_,L',G.coherent A L' hf,G.local_of_forget A L' α r hf,
    fun _ _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩

def space (s b U : ℕ) : Submodule ℝ (Index x s b U D → ℝ) where
  carrier := {v | Identities π v}
  zero_mem' := (zero_equations π s b U).linear
  add_mem' := by
    intro v w hv hw
    change Identities π v at hv
    change Identities π w at hw
    constructor
    · simp [hv.zero,hw.zero]
    · intro K hk u r hr i hi q hq
      simp only [Pi.add_apply,sum_add_distrib,hv.refine K hk u r hr i hi q hq,
        hw.refine K hk u r hr i hi q hq]
    · intro K J sub hj u r hr
      simp only [Pi.add_apply,sum_add_distrib,hv.drop sub hj u r hr,hw.drop sub hj u r hr]
  smul_mem' := by
    intro c v hv
    change Identities π v at hv
    constructor
    · simp [hv.zero]
    · intro K hk u r hr i hi q hq
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hv.refine K hk u r hr i hi q hq]
    · intro K J sub hj u r hr
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hv.drop sub hj u r hr]

end
end IntervalSums.Comparison.Pivot.Band.Indexed
