/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedLabels
public import IntervalSums.PhysicalJoint
public import IntervalSums.JointSourceRaw
public import IntervalSums.FullSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed representations at a full physical source

The coefficients of physical witnesses may have either sign. Positivity
is required only on the joint records. At the empty probe request the
raw marginals count a fixed descriptor and a fixed number by the same
linear functional for every seed, without conditioning on the descriptor.
-/
namespace IntervalSums.Signed.Source
open Classical Finset Anchor Anchor.Subdivision Anchor.Subdivision.Witness
  Comparison Comparison.Pivot Comparison.Pivot.Band Comparison.Pivot.Band.Indexed
  Labels.Multi Flow.Transcript
noncomputable section

variable {a D d f U s b h : ℕ} {hU : 0 < U} {c : Anchor.Cell}

private theorem blank_available (x : Anchor.Search.Requests) (s b U : ℕ) :
    blank _ _ _ ∈ available x s b U := by
  apply Batch.Budget.sparse_member (fun _ => 0) (by simp) (by simp)
  · intro i hi
    simp [Batch.Budget.active] at hi
  · intros
    rfl

section Point
variable {z : ℕ → ℝ} {g : ℝ} (W : Witness z D a d f (perfect a).size g c)
    (hz : Monotone z) (v : Full a D d f c) (t : Seed U hU)
    (hs : (univ : Finset (Fin (perfect a).size)).card ≤ s) (hh : 2 ≤ h)

include hs in
theorem descriptor_entry (b : ℕ) :
    compress (W.rows hz s b t) (Indexed.pack s b U univ v (blank _ _ _)) =
      if W.full hz = v then 1 else 0 := by
  rw [compress_pack _ hs _ (RawCode.visible_full _ (blank_available _ _ _ _))]
  let H := W.honest hz s
  change H.table.mass (Honest.accepts (Honest.responses (perfect a) s b t (fun _ => W.value hz))
    (H.holds univ v) (blank _ _ _)) = _
  rw [Honest.accepts_blank]
  simp only [Honest.table,Fintype.sum_unique,H.holds_iff hs]
  rfl

include hs in
theorem empty_entry (b h : ℕ) :
    W.jointEntry hz s b h t
      (RawCode.blank _ _ _ _,Indexed.pack s b U univ v (blank _ _ _)) =
        if W.full hz = v then 1 else 0 := by
  rw [jointEntry,descriptor_entry W hz v t hs]
  have he : Panel.truth h (W.rawAnswer hz)
      (RawCode.blank (perfect a) h d (LeafName (perfect a).size D f)) = 1 := by
    rw [RawCode.blank,Panel.truth_encode _ (by simp)]
    exact if_pos (by funext i; exact (notMem_empty _ i.property).elim)
  rw [he,one_mul]

include hs hh in
theorem single_entry (b : ℕ) (i : Fin (perfect a).size) (y : Number d) :
    W.jointEntry hz s b h t
      (Panel.encode h {i} (RawCode.one v i y),Indexed.pack s b U univ v (blank _ _ _)) =
        if W.full hz = v ∧ W.value hz i = y then 1 else 0 := by
  have hk : ({i} : Finset (Fin (perfect a).size)).card ≤ h := by simp; omega
  rw [jointEntry,descriptor_entry W hz v t hs,Panel.truth_encode _ hk]
  by_cases hv : W.full hz = v
  · subst v
    have he : (RawCode.one (W.full hz) i y = fun j => W.rawAnswer hz j.val) ↔ W.value hz i = y := by
      constructor
      · intro e
        exact (congrArg Prod.snd (congrFun e ⟨i,by simp⟩)).symm
      · intro e
        funext j
        rw [mem_singleton.mp j.property]
        exact Prod.ext (W.name_full hz _) e.symm
    simp only [he,if_true,mul_one,true_and]
  · simp [hv]

end Point

variable {Ω : Type} [Fintype Ω] {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) D a d f (perfect a).size (g ω) c)
    (hz : ∀ ω, Monotone (z ω)) (p : Ω → ℝ) (v : Full a D d f c)
    (t : Seed U hU)

def total := eval p (fun ω => if (W ω).full (hz ω) = v then 1 else 0)

def marginal (i : Fin (perfect a).size) (y : Number d) :=
  eval p (fun ω => if (W ω).full (hz ω) = v ∧ (W ω).value (hz ω) i = y then 1 else 0)

theorem marginal_total (i : Fin (perfect a).size) :
    ∑ y, marginal W hz p v i y = total W hz p v := by
  unfold marginal total eval
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases he : (W ω).full (hz ω) = v <;> simp [he,mul_ite]

theorem total_sum : ∑ v, total W hz p v = ∑ ω, p ω := by
  unfold total eval
  rw [sum_comm]
  simp [mul_ite]

variable (hp : Positive p (fun ω => (W ω).jointEntry (hz ω) s b h t))
    (hs : (univ : Finset (Fin (perfect a).size)).card ≤ s) (hh : 2 ≤ h)

include hp in
theorem feasible :
    Joint.Feasible (localSpace (profile a D d f c) (admitPaths a D d f c) t s b h)
      (table p (fun ω => (W ω).jointEntry (hz ω) s b h t)) :=
  Signed.feasible p _ hp fun ω => (W ω).feasible_joint (hz ω) s b h t

include hp hs in
theorem total_nonneg : 0 ≤ total W hz p v := by
  have ht := hp (RawCode.blank _ _ _ _,Indexed.pack s b U univ v (blank _ _ _))
  simpa only [table, empty_entry _ _ _ _ hs, total] using ht

def raw := Indexed.sourceRaw (feasible W hz p t hp) hs hh v

theorem single_mass (i : Fin (perfect a).size) (y : Number d) :
    let L := raw W hz p v t hp hs hh
    L.W.mass (L.single i y (blank _ _ _)) = marginal W hz p v i y := by
  change eval p (fun ω => (W ω).jointEntry (hz ω) s b h t
    (Panel.encode h {i} (RawCode.one v i y),Indexed.pack s b U univ v (blank _ _ _))) = _
  simp only [single_entry _ _ _ _ hs hh, marginal]

theorem single_total (i : Fin (perfect a).size) :
    let L := raw W hz p v t hp hs hh
    (∑ y, L.W.mass (L.single i y (blank _ _ _))) = total W hz p v :=
  (sum_congr rfl fun y _ => single_mass W hz p v t hp hs hh i y).trans
    (marginal_total W hz p v i)

/-- Any adaptive search recovers the same single-mark marginal. -/
theorem mass_sum {k : ℕ} (F : Scale (perfect a) (perfect a).size k b s)
    (P : Fin (perfect a).size → Rule d) (i : Fin (perfect a).size) (y : Number d) :
    ∑ u, (raw W hz p v t hp hs hh).mass P F hs u i y = marginal W hz p v i y := by
  let L := raw W hz p v t hp hs hh
  let R := search P t F univ hs
  exact (Padding.total 0 L.hz (L.legal i y) (R.causal_ask (Nat.clog 2 U)) R.decreases
    (R.cover_sparse (Band.thin P t F univ hs) _)).trans (single_mass W hz p v t hp hs hh i y)

section FullBudget

variable {I : Type} [Fintype I] (α r : I → ℝ)
    (pos : ∀ t : Seed U hU, Positive p (fun ω => (W ω).jointEntry (hz ω) (2^a) 0 h t))

def tables : Full.Tables v
    (RawCode (profile a D d f c) (admitPaths a D d f c) (2^a) 0 U h) U hU :=
  fun t => raw W hz p v t (pos t) (full_cap a) hh

/-- A descriptor outside the physical family contributes zero even if
the header type contains descriptors with larger nominal cell ranges. -/
theorem loss_zero (hout : ∀ ω, (W ω).full (hz ω) ≠ v)
    (u : Replies (perfect a).size (walks (2^a) 0) U) (i : Fin (perfect a).size) :
    Full.loss v α r (tables W hz p v hh pos) t u i = 0 := by
  let L := tables W hz p v hh pos t
  let P := (profile a D d f c).sourceRules (admitPaths a D d f c) v α r
  have he (y : Number d) : L.mass P (full_scale a) (full_cap a) u i y = 0 := by
    have hz' : (∑ z, L.mass P (full_scale a) (full_cap a) z i y) = 0 :=
      (mass_sum W hz p v t (pos t) (full_cap a) hh (full_scale a) P i y).trans
        (by simp [marginal,eval,hout])
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => L.W.nonneg _)).mp hz' u (mem_univ _)
  unfold Full.loss Cells.loss
  exact sum_eq_zero fun y _ => mul_eq_zero_of_left (he y) _

/-- The nonnegative source estimate applies to signed coefficients.
No division by the mass of a descriptor occurs. -/
theorem charge (hd : d+10 ≤ U) (hn : D^4 ≤ U) :
    (∑ t, ∑ u, ∑ i, Full.loss v α r (tables W hz p v hh pos) t u i) ≤
      Fintype.card (Seed U hU) * (2 * total W hz p v * Grid.total α) := by
  by_cases hv : ∃ ω, (W ω).full (hz ω) = v
  · obtain ⟨ω,hω⟩ := hv
    have he : Full.InBounds v := hω ▸ in_bounds (W ω) (hz ω)
    let t₀ : Seed U hU := Classical.arbitrary _
    exact Full.charge v α r (tables W hz p v hh pos) he hd hn
      (marginal W hz p v) (fun t => single_mass W hz p v t (pos t) (full_cap a) hh)
      (total_nonneg W hz p v t₀ (pos t₀) (full_cap a)) (marginal_total W hz p v)
  have hout := not_exists.mp hv
  simp [loss_zero W hz p v _ hh α r pos hout,total,eval,hout]

theorem charge_sum (hd : d+10 ≤ U) (hn : D^4 ≤ U) :
    (∑ v, ∑ t, ∑ u, ∑ i, Full.loss v α r (tables W hz p v hh pos) t u i) ≤
      Fintype.card (Seed U hU) * (2 * (∑ ω, p ω) * Grid.total α) := by
  refine (sum_le_sum fun v _ => charge W hz p v hh α r pos hd hn).trans_eq ?_
  rw [← mul_sum, ← sum_mul, ← mul_sum, total_sum]

end FullBudget
end
end IntervalSums.Signed.Source
