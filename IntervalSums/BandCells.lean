/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandLabels
public import IntervalSums.BandRisk
public import IntervalSums.ComparisonQuantile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Quantiles chosen from the visible cells

Each cell has a first index, a positive number of marks and a monotone
map from raw numbers to physical coordinates. An unrefined mark can use
a singleton cell with constant map. A retained index keeps its cell on
restriction. Quantiles depend on this cell and the objective, so the
same rule is used wherever the cell occurs.
-/

namespace IntervalSums.Comparison.Pivot.Band
open Finset Anchor.Search Requests Batch Adaptive Flow.Transcript
noncomputable section

/-- Global indices run from 0 to m inclusive. A cell starting at a
declared index reserves one global bin per mark, possibly leaving some
of the reserved bins unused. -/
structure Cells (Z : Type) (m d : ℕ) where
  first : Z → ℕ
  n : Z → ℕ
  V : Z → Number d → ℝ
  pos : ∀ c, 0 < n c
  end_le : ∀ c, first c + n c ≤ m + 1
  mono : ∀ c, Monotone (V c)

namespace Cells

variable {Z A C : Type} [Fintype A] {m d U s b a : ℕ} {hU : 0 < U} {x : Requests}
    {D : Finset (Fin x.size) → Type}
    (G : Cells Z m d) (α r : Z → A → ℝ)

def k (c : Z) :=
  (quantile_thresholds (α c) (r c) (G.mono c) (G.pos c)).choose

def bins (c : Z) : Bins d (G.k α r c) :=
  (quantile_thresholds (α c) (r c) (G.mono c) (G.pos c)).choose_spec.choose

theorem quantiles (c : Z) :
    Quantiles (α c) (r c) (G.V c) (G.n c) (G.k α r c) (G.bins α r c) :=
  (quantile_thresholds (α c) (r c) (G.mono c) (G.pos c)).choose_spec.choose_spec

def rule (c : Z) : Rule d where
  start := G.first c
  last := G.k α r c
  cut := (G.bins α r c).cut
  read := G.V c ∘ (G.bins α r c).cut
  mono := (G.mono c).comp (G.bins α r c).mono

theorem rule_end (c : Z) : (G.rule α r c).stop < G.first c + G.n c :=
  Nat.add_lt_add_left (G.quantiles α r c).fewer _

theorem singleton {c : Z} (hc : G.n c = 1) :
    (G.rule α r c).stop = G.first c := by
  have he := G.rule_end α r c
  have hu : G.first c ≤ (G.rule α r c).stop := (G.rule α r c).start_le
  omega

theorem singleton_answer {c : Z} (hc : G.n c = 1) (j : ℕ) (v : Bool) :
    (G.rule α r c).answer j v = decide (G.first c ≤ j) := by
  unfold Rule.answer
  rw [G.singleton α r hc]
  change (if j < G.first c then false else if G.first c ≤ j then true else v) = _
  rcases lt_or_ge j (G.first c) with h|h
  · simp [h,not_le.mpr h]
  · simp [h,not_lt.mpr h]

variable (name : ∀ K, D K → Fin x.size → Z)

def rules (K : Finset (Fin x.size)) (u : D K) (i : Fin x.size) :=
  G.rule α r (name K u i)

/-- An unrefined mark is read exactly on every search transcript. -/
theorem proxy_constant {K : Finset (Fin x.size)} (u : D K) (i : Fin x.size)
    {v : ℝ} (hv : ∀ y, G.V (name K u i) y = v) (t : Seed U hU)
    {R : ℕ} (z : Replies x.size R U) : proxy x (G.rules α r name K u) t m z i = v :=
  hv _

/-- Only the relationships of cells named on the current descriptor
are tested. There is no global assignment of names to unobserved marks. -/
def Visible (s : ℕ) : Prop :=
  ∀ K : Finset (Fin x.size), K.card ≤ s → ∀ u : D K,
    ∀ i ∈ x.kept K, ∀ j ∈ x.kept K, x.leftOf i j →
      name K u i = name K u j ∨
      (G.first (name K u i) + G.n (name K u i) ≤ G.first (name K u j) ∧
        ∀ y v, G.V (name K u i) y ≤ G.V (name K u j) v)

theorem local_rules [∀ K, Fintype (D K)] (L : Rows C x s b U D)
    (hforget : ∀ {K J : Finset (Fin x.size)} (sub : K ⊆ J), J.card ≤ s →
      ∀ v : D J, ∀ i ∈ x.kept K, name J v i = name K (L.forget sub v) i) :
    Local L (G.rules α r name) := by
  intro K J sub hj v i hi
  exact congrArg (G.rule α r) (hforget sub hj v i hi)

theorem ordered (hv : G.Visible name s) (K : Finset (Fin x.size)) (hk : K.card ≤ s)
    (u : D K) : Ordered x m (x.kept K) (G.rules α r name K u) where
  stop i _ := by
    have := (G.rule_end α r (name K u i)).trans_le (G.end_le _)
    exact Nat.le_of_lt_succ this
  pair i hi j hj hij := by
    rcases hv K hk u i hi j hj hij with he|⟨hs,ho⟩
    · exact Or.inl (congrArg (G.rule α r) he)
    exact Or.inr ⟨(G.rule_end α r _).trans_le hs,ho _ _⟩

theorem index_injective (x : Requests) {o i j : ℕ}
    (hi : o ≤ i) (hi' : i < o+x.size) (hj : o ≤ j) (hj' : j < o+x.size)
    (he : x.orderAt o i = x.orderAt o j) : i = j := by
  induction x generalizing o with
  | empty => simp only [size] at hi'; omega
  | pivot t l r hl hr =>
    rw [size] at hi' hj'
    have h₁ (u : ℕ) (hu : o < u) (hv : u < o+1+l.size) :=
      l.orderAt_lt (o := o+1) hu hv
    rw [orderAt,orderAt] at he
    split_ifs at he with h₁i h₂i h₁j h₂j h₃j h₄j h₅j h₆j
    · exact hl (o := o+1) h₁i h₂i h₁j h₂j he
    · have := h₁ i h₁i h₂i
      omega
    · have := h₁ i h₁i h₂i
      omega
    · have := h₁ j h₃j h₄j
      omega
    · exact hr (o := o+1+l.size) (by omega) (by omega) (by omega) (by omega)
        (Nat.add_left_cancel he)
    · omega
    · have := h₁ j h₅j h₆j
      omega
    · omega
    · omega

/-- On visible marks, equal starts force equal cell names. This lets
us use an enumeration of a cell's indices to capture every occurrence
of its rule, including ties in the physical coordinates. -/
theorem name_eq (hv : G.Visible name s) {K : Finset (Fin x.size)} (hk : K.card ≤ s)
    (u : D K) {i j : Fin x.size} (hi : i ∈ x.kept K) (hj : j ∈ x.kept K)
    (he : G.first (name K u i) = G.first (name K u j)) : name K u i = name K u j := by
  rcases lt_trichotomy (x.orderAt 0 i) (x.orderAt 0 j) with hl|hu|hr
  · rcases hv K hk u i hi j hj hl with h|⟨h,_⟩
    · exact h
    have := G.pos (name K u i)
    omega
  · have := index_injective x (Nat.zero_le i.val) (by simp) (Nat.zero_le j.val) (by simp) hu
    exact congrArg (name K u) (Fin.ext this)
  · rcases hv K hk u j hj i hi hr with h|⟨h,_⟩
    · exact h.symm
    have := G.pos (name K u j)
    omega

theorem sorted (hv : G.Visible name s) : Sorted x m s (G.rules α r name) :=
  G.ordered α r name hv

/-- Charging a whole visible cell needs only an enumeration of its marks.
The quantile cutoffs, readout, and agreement of all rules in the cell
follow from its name. -/
theorem mean_charge {K : Finset (Fin x.size)} (hv : G.Visible name s)
    (F : Scale x m a b s) (hk : K.card ≤ s) (u : D K) (c : Z)
    (e : Fin (G.n c) ↪ Fin x.size)
    (hs : ∀ i, e i ∈ x.kept K) (hr : ∀ i, name K u (e i) = c)
    (hall : ∀ j ∈ x.kept K, name K u j = c → ∃ i, e i = j)
    (tables : ∀ t : Seed U hU, GroupRaw C x s b d t e)
    (w : Fin (G.n c) → Number d → ℝ)
    (hd : d+10 ≤ U) (hn : G.n c ≤ U) (hw : Common tables w)
    {M : ℝ} (hM : 0 ≤ M) (ht : ∀ i, ∑ y, w i y = M) :
    (∑ t, ∑ z : Replies x.size (walks s b) U, ∑ i, ∑ y,
      weight (G.rules α r name K u) F hk (tables t) z i y *
        mismatch (α c) (r c) (G.V c y)
          (proxy x (G.rules α r name K u) t m z (e i))) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total (α c)) := by
  have he (j) (hj : j ∈ x.kept K)
      (hj' : G.rules α r name K u j = G.rule α r c) : ∃ i, e i = j := by
    let i : Fin (G.n c) := ⟨0,G.pos c⟩
    have hu : G.first (name K u j) = G.first c := congrArg Rule.start hj'
    have hh := G.name_eq name hv hk u hj (hs i) (hu.trans (congrArg G.first (hr i)).symm)
    exact hall j hj (hh.trans (hr i))
  exact Band.mean_charge (G.rules α r name K u) F hk (G.ordered α r name hv K hk u)
    (G.rule α r c) (G.bins α r c) hs (fun i => congrArg (G.rule α r) (hr i)) he
    rfl rfl tables w rfl hd hn hw hM ht (G.quantiles α r c)

end Cells
end
end IntervalSums.Comparison.Pivot.Band
