/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedSource
public import IntervalSums.PhysicalAnswer
public import IntervalSums.FlowSymmetrization
public import IntervalSums.SignedSampling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical mismatch under a signed representation

At each pivot the descriptor, its raw number and the whole adaptive
reply are visible together. Their joint masses are nonnegative even
when individual witness coefficients have either sign. Testing this
marginal against the physical mismatch identifies the source charge
with the signed expectation at the actual deterministic reply.
-/
namespace IntervalSums.Signed.Source
open Classical Finset Anchor Anchor.Subdivision Anchor.Subdivision.Witness
  Comparison Comparison.Pivot Comparison.Pivot.Band Comparison.Pivot.Band.Indexed
  Labels.Multi Flow.Transcript
noncomputable section

variable {a D d f U h : ℕ} {hU : 0 < U} {c : Anchor.Cell}
    {I : Type} [Fintype I] (α r : I → ℝ)

section Point
variable {z : ℕ → ℝ} {g : ℝ} (W : Witness z D a d f (perfect a).size g c)
    (hz : Monotone z) (v : Full a D d f c) (t : Seed U hU) (u : Answers a U)
    (i : Fin (perfect a).size) (y : Number d) (hh : 2 ≤ h)

def marked (h : ℕ) :
    RawCode (profile a D d f c) (admitPaths a D d f c) (2^a) 0 U h :=
  Padding.pack 0 (fun e => (Panel.encode h {i} (RawCode.one v i y),
    Indexed.pack (2^a) 0 U univ v e)) (Panel.invalid,none)
    (observed (policy α r a D d f c univ v) t (full_scale a) (full_cap a) u)

private theorem other (hne : W.full hz ≠ v)
    (e : Batch.Budget.Entry (perfect a).size (walks (2^a) 0) (steps U))
    (he : e ∈ visible (perfect a) (2^a) 0 U univ) :
    compress (W.rows hz (2^a) 0 t) (Indexed.pack (2^a) 0 U univ v e) = 0 := by
  rw [compress_pack _ (full_cap a) _ he]
  let H := W.honest hz (2^a)
  let R := Honest.responses (perfect a) (2^a) 0 t (fun _ : Unit => W.value hz)
  change H.table.mass (Honest.accepts R (H.holds univ v) e) = 0
  simp only [Honest.table,Fintype.sum_unique,Honest.accepts,H.holds_iff (full_cap a)]
  exact if_neg fun h => hne h.1

include hh in
theorem marked_entry :
    W.jointEntry hz (2^a) 0 h t (marked α r v t u i y h) =
      if W.full hz = v ∧ u = W.reply hz α r t ∧ W.value hz i = y then 1 else 0 := by
  let P := policy α r a D d f c univ v
  let q := observed P t (full_scale a) (full_cap a) u
  have he := RawCode.visible_full _ (Padding.mem_family.mp
    (permitted P t (full_scale a) (full_cap a) u))
  rw [marked,Padding.pack]
  by_cases hv : W.full hz = v
  · subst v
    have ht := single_entry W hz (W.full hz) t (full_cap a) hh 0 i y
    rw [jointEntry,descriptor_entry W hz (W.full hz) t (full_cap a)] at ht
    simp only [if_true,true_and,mul_one] at ht
    have hp := W.prob_eq hz α r t u
    rw [prob,wt,dif_pos (full_cap a)] at hp
    change (W.rows hz (2^a) 0 t).W.mass (Padding.pack 0
      ((W.rows hz (2^a) 0 t).entry univ (W.full hz)) (W.rows hz (2^a) 0 t).zero q) = _ at hp
    by_cases hq : Padding.valid 0 q
    · rw [if_pos hq,jointEntry,compress_pack _ (full_cap a) _ he,ht]
      rw [Padding.pack,if_pos hq] at hp
      rw [hp]
      by_cases hy : W.value hz i = y <;> simp [hy]
    · rw [if_neg hq,jointEntry]
      rw [Padding.pack,if_neg hq,(W.rows hz (2^a) 0 t).hz] at hp
      have hn : u ≠ W.reply hz α r t := by
        intro hu
        rw [if_pos hu] at hp
        exact zero_ne_one hp
      simp [hn,compress]
  · simp only [hv,false_and,if_false]
    by_cases hq : Padding.valid 0 q
    · rw [if_pos hq,jointEntry,other W hz v t hv _ he,mul_zero]
    rw [if_neg hq,jointEntry]
    simp [compress]

end Point

variable {Ω : Type} [Fintype Ω] {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) D a d f (perfect a).size (g ω) c)
    (hz : ∀ ω, Monotone (z ω)) (p : Ω → ℝ) (hh : 2 ≤ h)
    (pos : ∀ t : Seed U hU, Positive p (fun ω => (W ω).jointEntry (hz ω) (2^a) 0 h t))
    (t : Seed U hU) (i : Fin (perfect a).size)

private theorem eval_mul (f : Ω → ℝ) (b : ℝ) :
    eval p f * b = eval p (fun ω => f ω * b) := by
  simp only [eval,sum_mul,mul_assoc]

private theorem eval_sum {J : Type} [Fintype J] (f : J → Ω → ℝ) :
    ∑ j, eval p (f j) = eval p (fun ω => ∑ j, f j ω) := by
  simp only [eval,mul_sum]
  exact sum_comm

/-- Each single-pivot test can use the whole response vector, with no
assumption about the signs of the original witness coefficients. -/
theorem marked_test (F : Full a D d f c → Answers a U → Number d → ℝ) :
    (∑ v, ∑ u, ∑ y, (tables W hz p v hh pos t).mass
      (policy α r a D d f c univ v) (full_scale a) (full_cap a) u i y * F v u y) =
      eval p (fun ω => F ((W ω).full (hz ω)) ((W ω).reply (hz ω) α r t)
        ((W ω).value (hz ω) i)) := by
  change (∑ v, ∑ u, ∑ y, table p (fun ω => (W ω).jointEntry (hz ω) (2^a) 0 h t)
    (marked α r v t u i y h) * F v u y) = _
  simp only [table,marked_entry _ _ _ _ _ _ _ _ _ hh,eval_mul,eval_sum]
  apply congrArg (eval p)
  funext ω
  simp [ite_and,ite_mul]

/-- At one pivot, the integral witness specifies both positions in the
mismatch test. The distribution of this pair is nonnegative. -/
theorem position_test (F : ℝ → ℝ → ℝ) :
    (∑ v, ∑ u, ∑ y, (tables W hz p v hh pos t).mass
      (policy α r a D d f c univ v) (full_scale a) (full_cap a) u i y *
        F ((profile a D d f c).V (Full.names v i) y)
          (proxy (perfect a) (policy α r a D d f c univ v) t (perfect a).size u i)) =
      eval p (fun ω => F ((W ω).positions i)
        ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i)) := by
  rw [marked_test α r W hz p hh pos t i (fun v u y =>
    F ((profile a D d f c).V (Full.names v i) y)
      (proxy (perfect a) (policy α r a D d f c univ v) t (perfect a).size u i))]
  simp only [Full.names,name_full,read_value]
  rfl

theorem loss_eq :
    (∑ v, ∑ u, Full.loss v α r (tables W hz p v hh pos) t u i) =
      eval p (fun ω => mismatch α r ((W ω).positions i)
        ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i)) :=
  position_test α r W hz p hh pos t i (mismatch α r)

include hh pos in
/-- Absolute values may be taken *after* applying the signed functional
to each position test. This uses positivity on the marked records. -/
theorem position_abs (F : ℝ → ℝ → ℝ) :
    |eval p (fun ω => F ((W ω).positions i)
      ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i))| ≤
      eval p (fun ω => |F ((W ω).positions i)
        ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i)|) := by
  rw [← position_test α r W hz p hh pos t i F,
    ← position_test α r W hz p hh pos t i (fun x y => |F x y|)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun y _ => ?_
  have hp : 0 ≤ (tables W hz p v hh pos t).mass
      (policy α r a D d f c univ v) (full_scale a) (full_cap a) u i y :=
    (tables W hz p v hh pos t).W.nonneg _
  rw [abs_mul,abs_of_nonneg hp]

include hh pos in
/-- Sum over seeds of the actual physical mismatches, evaluated with
the original signed coefficients. -/
theorem mismatch_bound (hd : d+10 ≤ U) (hn : D^4 ≤ U) :
    (∑ t : Seed U hU, eval p (fun ω => ∑ i, mismatch α r ((W ω).positions i)
      ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i))) ≤
      Fintype.card (Seed U hU) * (2 * (∑ ω, p ω) * Grid.total α) := by
  refine le_trans (le_of_eq ?_) (charge_sum W hz p hh α r pos hd hn)
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← eval_sum p (fun i ω => mismatch α r ((W ω).positions i)
    ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i))]
  simp_rw [← loss_eq α r W hz p hh pos t]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

include hh pos in
theorem mismatch_average (hd : d+10 ≤ U) (hn : D^4 ≤ U) :
    (Flow.Law.uniform (Seed U hU)).avg (fun t => eval p (fun ω =>
      ∑ i, mismatch α r ((W ω).positions i)
        ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i))) ≤
      2 * (∑ ω, p ω) * Grid.total α := by
  rw [Flow.Law.uniform_avg,inv_mul_le_iff₀ (by positivity)]
  exact mismatch_bound α r W hz p hh pos hd hn

private theorem eval_avg {J : Type} (L : Flow.Law J) (F : Ω → J → ℝ) :
    eval p (fun ω => L.avg (F ω)) = L.avg (fun j => eval p (fun ω => F ω j)) := by
  simp only [eval,Flow.Law.avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hh pos in
theorem score_bound (hd : d+10 ≤ U) (hn : D^4 ≤ U)
    (F : Seed U hU → Fin (perfect a).size → ℝ → ℝ → ℝ)
    (hf : ∀ t i x y, F t i x y ≤ mismatch α r x y) :
    eval p (fun ω => (Flow.Law.uniform (Seed U hU)).avg (fun t =>
      ∑ i, F t i ((W ω).positions i)
        ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i))) ≤
      2 * (∑ ω, p ω) * Grid.total α := by
  rw [eval_avg]
  refine le_trans ?_ (mismatch_average α r W hz p hh pos hd hn)
  apply Flow.Law.avg_mono
  intro t _
  change Seed U hU at t
  change eval p (fun ω => ∑ i, F t i ((W ω).positions i)
      ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i)) ≤
    eval p (fun ω => ∑ i, mismatch α r ((W ω).positions i)
      ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i))
  rw [← eval_sum p (fun i ω => F t i ((W ω).positions i)
      ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i)),
    ← eval_sum p (fun i ω => mismatch α r ((W ω).positions i)
      ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i))]
  refine sum_le_sum fun i _ => ?_
  rw [← position_test α r W hz p hh pos t i (F t i),← loss_eq α r W hz p hh pos t i]
  unfold Full.loss Cells.loss
  refine sum_le_sum fun v _ => sum_le_sum fun u _ => sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_left (hf t i _ _) ((tables W hz p v hh pos t).W.nonneg _)

include hh in
/-- A source may occur with a word-dependent multiplicity. For the
rounding criterion it suffices to observe its weighted local records. -/
theorem observable_gap {C : Type} {M : Ω → C → ℝ} (w : Ω → ℝ)
    (ho : ∀ (t : Seed U hU) e,
      Observable M (fun ω => w ω * (W ω).jointEntry (hz ω) (2^a) 0 h t e))
    (hd : d+10 ≤ U) (hn : D^4 ≤ U)
    (F : Seed U hU → Fin (perfect a).size → ℝ → ℝ → ℝ)
    (hf : ∀ t i x y, F t i x y ≤ mismatch α r x y) :
    Observable M (fun ω => w ω * (2 * Grid.total α -
      (Flow.Law.uniform (Seed U hU)).avg (fun t =>
        ∑ i, F t i ((W ω).positions i)
          ((W ω).decoded (hz ω) α r t ((W ω).reply (hz ω) α r t) i)))) := by
  intro q hq
  let p := fun ω => q ω * w ω
  have hp (t : Seed U hU) : Positive p (fun ω => (W ω).jointEntry (hz ω) (2^a) 0 h t) := by
    intro e
    simpa only [table,eval,p,mul_assoc] using ho t e q hq
  have h := score_bound α r W hz p hh hp hd hn F hf
  simp only [eval,← mul_assoc,mul_sub,sum_sub_distrib,← sum_mul,sub_nonneg]
  exact h.trans_eq (by unfold p; ring)

end
end IntervalSums.Signed.Source
