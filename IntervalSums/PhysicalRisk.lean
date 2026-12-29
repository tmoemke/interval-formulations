/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FullSource
public import IntervalSums.PhysicalRows
public import IntervalSums.PhysicalBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The proxy distribution of a physical rank block

All marks use one search. The random variables are the seed and the
answers in its complete transcript. On a truthful integral table the
one-mark marginal at each transcript is supported on the actual local
number. The generic source inequality therefore controls discrepancies
from the actual merged positions of the subdivision.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Flow Flow.Transcript
noncomputable section

variable {z : ℕ → ℝ} {a D d f U : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    {I : Type} [Fintype I] (α r : I → ℝ)

def fullTables (h : 0 < U) : Full.Tables (W.full hz) (Unit → Prop) U h :=
  fun t => W.sourceRaw hz (2^a) 0 t

theorem source_bound (hd : d+10 ≤ U) (hn : D^4 ≤ U) (h : 0 < U) :
    (∑ t, ∑ y, ∑ i, Full.loss (W.full hz) α r (W.fullTables hz h) t y i) ≤
      Fintype.card (Seed U h) * (2 * Grid.total α) := by
  simpa only [mul_one] using
    Full.charge (W.full hz) α r (W.fullTables hz h) (in_bounds W hz) hd hn
      (W.rawMass hz) (fun t => W.single_mass hz (2^a) 0 t (full_cap a))
      zero_le_one (W.rawMass_total hz)

def policy (a D d f : ℕ) (c : Cell) :=
  (profile a D d f c).rules ((profile a D d f c).charges α r) (fun _ => r)
    ((profile a D d f c).name (admitPaths a D d f c))

abbrev Answers (a U : ℕ) := Replies (perfect a).size (walks (2^a) 0) U

variable (t : Seed U hU) (y : Answers a U)

def prob := wt (W.rows hz (2^a) 0 t) t (full_scale a) (policy α r a D d f c)
    univ (W.full hz) y

def decoded := proxy (perfect a) (policy α r a D d f c univ (W.full hz)) t
    (perfect a).size y

def positions (i : Fin (perfect a).size) := (merge z c W.b W.e ((perfect a).orderAt 0 i)).lo

theorem prob_nonneg : 0 ≤ W.prob hz α r t y :=
  wt_nonneg _ _ _ _ _ _ _

theorem prob_total : ∑ y, W.prob hz α r t y = 1 := by
  have ht := Band.mass (W.rows hz (2^a) 0 t) t (full_scale a) (policy α r a D d f c)
    (full_cap a) (W.full hz)
  simp only [measures,FiberLaw.outcomes,Law.avg,mul_one] at ht
  refine ht.trans ?_
  let H := W.honest hz (2^a)
  have he : H.holds univ (W.full hz) () := ⟨full_cap a,rfl⟩
  change H.table.mass (Honest.accepts
    (Honest.responses (perfect a) (2^a) 0 t (fun _ : Unit => W.value hz))
    (H.holds univ (W.full hz)) (blank _ _ _)) = 1
  rw [Honest.accepts_blank]
  simp only [Honest.table,Fintype.sum_unique,show (default : Unit) = () from rfl,he,if_true]
  rfl

theorem single_prob (i : Fin (perfect a).size) (v : Number d) :
    (W.fullTables hz hU t).mass (policy α r a D d f c univ (W.full hz))
      (full_scale a) (full_cap a) y i v =
        if W.value hz i = v then W.prob hz α r t y else 0 := by
  let H := W.honest hz (2^a)
  let R := Honest.responses (perfect a) (2^a) 0 t (fun _ : Unit => W.value hz)
  let q := observed (policy α r a D d f c univ (W.full hz)) t (full_scale a) (full_cap a) y
  let E := H.holds univ (W.full hz)
  simp only [prob,wt,dif_pos (full_cap a)]
  change H.table.mass (Padding.pack 0 (Honest.accepts R (fun ω => E ω ∧ W.value hz i = v))
    (fun _ => False) q) =
      if W.value hz i = v then
        H.table.mass (Padding.pack 0 (Honest.accepts R E) (fun _ => False) q) else 0
  by_cases hv : W.value hz i = v
  · simp [hv]
  have h0 : Honest.accepts R (fun _ => False) = fun _ _ => False := by
    funext w ω
    simp [Honest.accepts]
  simp [hv,h0,Padding.pack,H.zero]

theorem loss_eq (i : Fin (perfect a).size) :
    Full.loss (W.full hz) α r (W.fullTables hz hU) t y i =
      W.prob hz α r t y * mismatch α r (W.positions i) (W.decoded hz α r t y i) := by
  change (∑ v, (W.fullTables hz hU t).mass (policy α r a D d f c univ (W.full hz))
      (full_scale a) (full_cap a) y i v *
      mismatch α r ((profile a D d f c).V
        ((profile a D d f c).name (admitPaths a D d f c) univ (W.full hz) i) v)
        (W.decoded hz α r t y i)) = _
  rw [sum_eq_single (W.value hz i)]
  · rw [W.single_prob hz α r t y, if_pos rfl, W.name_full hz, W.read_value hz]
    rfl
  · intro j _ hj
    rw [W.single_prob hz α r t y, if_neg (Ne.symm hj),zero_mul]
  · simp

theorem mismatch_bound (hd : d+10 ≤ U) (hn : D^4 ≤ U) (h : 0 < U) :
    (∑ t : Seed U h, ∑ y, W.prob hz α r t y *
      ∑ i, mismatch α r (W.positions i) (W.decoded hz α r t y i)) ≤
      Fintype.card (Seed U h) * (2 * Grid.total α) := by
  simpa only [W.loss_eq hz α r, mul_sum] using W.source_bound hz α r hd hn h

end
end IntervalSums.Anchor.Subdivision.Witness
