/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SparseAllocation
public import IntervalSums.Upper

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting sparse comparison tables with their descriptors

The LP uses the maximum number of retained pivots and walks, even if a
particular execution stops early. We allow all numbers of descriptors
up to that maximum. The choice of the names and the allocation of walks
are both included, without reserving the worst search at every mark.
-/
namespace IntervalSums.Upper
open Classical Finset Comparison Comparison.Batch.Budget Anchor
noncomputable section

namespace Allocation

variable {m : ℕ} (x : Allocation m)

def excess := m - Nat.log 2 x.selected

def pivots := x.selected * (x.excess + 2)

def walks := x.selected * (x.excess + 2)^2

def envelope (P k : ℕ) := request P k m x.pivots x.excess x.walks

theorem selected_le : x.selected ≤ x.pivots :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem covered (hs : 0 < x.selected) : 2^m ≤ x.pivots * 2^x.excess :=
  (Search.ratio_index hs x.within).1.trans (Nat.mul_le_mul_right _ x.selected_le)

theorem bits_le (P k : ℕ) : x.bits P k ≤ x.envelope P k := by
  rw [bits]
  split
  · exact Nat.zero_le _
  rename_i hs
  have hw := Search.comparison_count (Nat.pos_of_ne_zero hs)
    (Search.ratio_index (Nat.pos_of_ne_zero hs) x.within).1 x.searches (m := m)
  have hv : x.retained ≤ x.pivots := x.ancestors
  unfold envelope request Description.bits
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hv)
    (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ hv))))
    (Nat.mul_le_mul_right _ hw)

theorem cubic_envelope (P k : ℕ) :
    (x.envelope P k : ℝ)^3 ≤ (unitCost P k price)^3 * x.selected * ((2:ℝ)^m)^2 := by
  by_cases hs : x.selected = 0
  · simp [envelope,request,pivots,walks,hs,Description.bits]
  exact cubic P k (Search.ratio_index (Nat.pos_of_ne_zero hs) x.within).2
    le_rfl _ le_rfl

theorem full_envelope (P k : ℕ) :
    (x.envelope P k : ℝ) ≤ unitCost P k price * (2:ℝ)^m := by
  have hu : 0 ≤ unitCost P k price := by unfold unitCost price; positivity
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  have hs : (x.selected:ℝ) ≤ 2^m := by exact_mod_cast x.within
  apply (x.cubic_envelope P k).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (unitCost P k price)^3)) (by positivity : 0 ≤ ((2:ℝ)^m)^2)).trans_eq (by ring)

/-- The sparse table keeps the names in the original pivot tree. -/
theorem sparse_card (P k : ℕ) {q R v : ℕ} (hq : q ≤ 2^m) (hr : R ≤ x.walks) (hv : v ≤ x.pivots) :
    (sparse q R v (Nat.clog 2 (U P k)) (steps (U P k))).card ≤ 2^(2*x.envelope P k) := by
  by_cases hs : x.selected = 0
  · have hR : R = 0 := by simpa [walks,hs] using hr
    subst R
    apply le_trans _ (Nat.one_le_two_pow)
    apply card_le_one.mpr
    intro a _ b _
    funext i
    exact Fin.elim0 i.1.2
  have hsub : sparse q R v (Nat.clog 2 (U P k)) (steps (U P k)) ⊆
      sparse q R x.pivots (Nat.clog 2 (U P k)) (steps (U P k)) := by
    intro r hr'
    obtain ⟨l,hl,hb⟩ := mem_biUnion.mp hr'
    obtain ⟨h₁,h₂⟩ := mem_sparseShapes.mp hl
    exact mem_biUnion.mpr ⟨l,mem_sparseShapes.mpr ⟨h₁,h₂.trans hv⟩,hb⟩
  apply ((card_le_card hsub).trans (Comparison.Batch.Budget.sparse_card R _ _
    (hq.trans (x.covered (Nat.pos_of_ne_zero hs))))).trans
  apply Nat.pow_le_pow_right (by decide)
  have hd : x.pivots * (x.excess + 3) ≤ Description.bits m x.pivots x.excess (width P k) :=
    (Nat.mul_le_mul_left _ (show x.excess + 3 ≤ 4*x.excess + 8*width P k + 14 by omega)).trans
      (Nat.le_add_right _ _)
  let c := 36 * steps (U P k) + 11
  have h₁ : c * R ≤ x.walks * c := (Nat.mul_le_mul_left c hr).trans_eq (Nat.mul_comm ..)
  have h₂ : R ≤ c * R := Nat.le_mul_of_pos_left _ (by unfold c; omega)
  change _ + R + c*R ≤ 2 * (Description.bits m x.pivots x.excess (width P k) + x.walks*c)
  omega

private theorem empty_shape {a : Shape} (hp : a.Pruned) (ha : a.marks = 0) : a = .leaf 0 := by
  cases a with
  | leaf n => rw [Shape.marks] at ha; rw [ha]
  | fork l r => exact ((lt_irrefl 0) (ha ▸ (show 0 < (Shape.fork l r).marks from hp.1))).elim

private theorem empty_description (m d : ℕ) : Subsingleton (Description m 0 d) := by
  constructor
  rintro ⟨l,r,h,hp,_,i,u⟩ ⟨l',r',h',hp',_,i',u'⟩
  have el := empty_shape hp.1 (by omega)
  have er := empty_shape hp.2 (by omega)
  have el' := empty_shape hp'.1 (by omega)
  have er' := empty_shape hp'.2 (by omega)
  have ei : i = i' := Subtype.ext (funext fun j => Fin.elim0 j)
  have eu : u = u' := funext fun j => Fin.elim0 j
  subst l r l' r' i u
  rfl

/-- Choosing fewer than v marks increases the logarithmic factor in the
ordered-list code. Adding floor(v/j) bits per marked index suffices. -/
private theorem short_code {j v b d : ℕ} (hj : 0 < j) (hv : j ≤ v) (hc : 2^m ≤ v * 2^b) :
    2^m ≤ j * 2^(b + v/j) ∧
    Description.bits m j (b + v/j) d ≤ Description.bits m v b d + 4*v := by
  constructor
  · have h1 := Nat.mod_lt v hj
    have h2 := Nat.mod_add_div v j
    have h3 := Nat.mul_le_mul_left j (show v/j+1 ≤ 2^(v/j) from Nat.lt_two_pow_self)
    rw [Nat.mul_add, Nat.mul_one] at h3
    rw [pow_add, Nat.mul_comm (2^b), ← Nat.mul_assoc]
    exact hc.trans (Nat.mul_le_mul_right _ (by omega))
  have hs := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left (2^m) hv)
  unfold Description.bits
  have h1 := Nat.mul_le_mul_right (4*b + 8*d + 14) hv
  have h4 := Nat.div_mul_le_self v j
  have hh : j * (4*(b + v/j) + 8*d + 14) = j * (4*b + 8*d + 14) + 4*(v/j*j) := by ring
  omega

def descriptorBits (P k : ℕ) := Description.bits m x.pivots x.excess (width P k)

private theorem description_bound (P k : ℕ) {j : ℕ} (hj : j ≤ x.pivots) :
    Finite (Description m j (D P k)) ∧
      Nat.card (Description m j (D P k)) ≤ 2^(x.descriptorBits P k + 4*x.pivots) := by
  by_cases hj' : j = 0
  · subst j
    letI := empty_description m (D P k)
    refine ⟨inferInstance,?_⟩
    have hu := Nat.card_le_card_of_injective (fun _ : Description m 0 (D P k) => ())
      (fun a b _ => Subsingleton.elim a b)
    rw [Nat.card_unique (α := Unit)] at hu
    exact hu.trans Nat.one_le_two_pow
  have hs : 0 < x.selected := by
    by_contra! h
    simp [pivots,Nat.eq_zero_of_le_zero h] at hj
    contradiction
  obtain ⟨hb,hb'⟩ := short_code (d := width P k) (Nat.pos_of_ne_zero hj') hj (x.covered hs)
  have hD : 0 < D P k := by unfold D; omega
  obtain ⟨e⟩ := Description.encoding (Nat.pos_of_ne_zero hj') hD hb
    (Nat.le_pow_clog (by decide : 1 < 2) (D P k))
  refine ⟨Finite.of_injective e e.injective,?_⟩
  apply (Nat.card_le_card_of_injective _ e.injective).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) hb'

abbrev Descriptors (P k : ℕ) := Σ j : Fin (x.pivots+1), Description m j (D P k)

theorem descriptors_finite (P k : ℕ) : Finite (x.Descriptors P k) := by
  letI : ∀ j : Fin (x.pivots+1), Finite (Description m j (D P k)) :=
    fun j => (x.description_bound P k (Nat.le_of_lt_succ j.isLt)).1
  unfold Descriptors
  infer_instance

theorem descriptors_card (P k : ℕ) :
    Nat.card (x.Descriptors P k) ≤ 2^(2*x.descriptorBits P k) := by
  letI : ∀ j : Fin (x.pivots+1), Finite (Description m j (D P k)) :=
    fun j => (x.description_bound P k (Nat.le_of_lt_succ j.isLt)).1
  rw [Descriptors,Nat.card_sigma]
  apply (sum_le_card_nsmul _ _ _ (fun j _ =>
    (x.description_bound P k (Nat.le_of_lt_succ j.isLt)).2)).trans
  rw [card_univ,Fintype.card_fin,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (show x.pivots+1 ≤ 2^x.pivots from Nat.lt_two_pow_self)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hd : 5*x.pivots ≤ x.descriptorBits P k := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (show 5 ≤ 4*x.excess + 8*width P k + 14 by omega)).trans
      (Nat.le_add_right _ _)
  omega

/-- The pivot universe q can omit the two block endpoints. The table
permits every sparse walk record and every compatible descriptor list,
including the empty list. -/
abbrev Messages (P k q : ℕ) := x.Descriptors P k ×
  ↥(sparse q x.walks x.pivots (Nat.clog 2 (U P k)) (steps (U P k)))

theorem messages_finite (P k q : ℕ) : Finite (x.Messages P k q) := by
  letI := x.descriptors_finite P k
  unfold Messages
  infer_instance

theorem messages_card (P k : ℕ) {q : ℕ} (hq : q ≤ 2^m) :
    Nat.card (x.Messages P k q) ≤ 2^(4*x.envelope P k) := by
  rw [Messages,Nat.card_prod,Nat.card_eq_fintype_card (α := ↥(sparse ..)), Fintype.card_coe]
  apply (Nat.mul_le_mul (x.descriptors_card P k) (x.sparse_card P k hq le_rfl le_rfl)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h : x.descriptorBits P k ≤ x.envelope P k := Nat.le_add_right _ _
  omega

end Allocation

def AllocationFamily.envelopeTables {m : ℕ} (F : AllocationFamily m) (P : ℕ) :
    Tables P m Allocation.price 68 where
  up k := ∑ i, ((F.up k i).envelope P k : ℝ)
  verify k i := ((F.verify k i).envelope P k : ℝ)
  grid k t l := ((F.grid k t l).envelope P k : ℝ)
  up_le k _ := by
    apply (sum_le_sum (s := univ) (fun i _ => (F.up k i).full_envelope P k)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Full.resolution]
    push_cast
    exact le_of_eq (by ring)
  verify_nonneg _ _ := Nat.cast_nonneg _
  grid_nonneg _ _ _ := Nat.cast_nonneg _
  verify_le k _ i _ := by
    have hu : 0 ≤ unitCost P k Allocation.price := by unfold unitCost Allocation.price; positivity
    apply ((F.verify k i).cubic_envelope P k).trans
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat]
    have he := count_le i (F.narrow k i)
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat] at he
    gcongr
  grid_le k _ t _ l _ := by
    have hu : 0 ≤ unitCost P k Allocation.price := by unfold unitCost Allocation.price; positivity
    apply ((F.grid k t l).cubic_envelope P k).trans
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat]
    have he := retain_fraction t l (F.coarser k t l) (F.multiples k t l) (F.active k t l)
    simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat] at he
    gcongr

namespace AllocationFamily
variable {m : ℕ} (F : AllocationFamily m)

/-- Independent choices of all the sparse messages included at one node.
Any consistency conditions can only decrease this count. -/
abbrev AtDistance (P k : ℕ) :=
  (∀ i, (F.up k i).Messages P k (Full.resolution m k)) ×
  (∀ i : Fin (m+1), (F.verify k i).Messages P k (Full.resolution m k)) ×
  (∀ t l : Fin (m+1), (F.grid k t l).Messages P k (Full.resolution m k))

abbrev Messages (P : ℕ) := ∀ k : Fin (Full.cap m), F.AtDistance P k

theorem finite (P : ℕ) : Finite (F.Messages P) := by
  letI : ∀ (k : ℕ) (i : Fin (1+k)), Finite ((F.up k i).Messages P k (Full.resolution m k)) :=
    fun k i => (F.up k i).messages_finite P k _
  letI : ∀ (k : ℕ) (i : Fin (m+1)), Finite ((F.verify k i).Messages P k (Full.resolution m k)) :=
    fun k i => (F.verify k i).messages_finite P k _
  letI : ∀ (k : ℕ) (i j : Fin (m+1)),
      Finite ((F.grid k i j).Messages P k (Full.resolution m k)) :=
    fun k i j => (F.grid k i j).messages_finite P k _
  unfold Messages AtDistance
  infer_instance

private theorem combine {ι : Type} [Fintype ι] {A : ι → Type} {cost : ι → ℕ}
    (hc : ∀ i, Nat.card (A i) ≤ 2^(4*cost i)) :
    Nat.card (∀ i, A i) ≤ 2^(4 * ∑ i, cost i) := by
  rw [Nat.card_pi,mul_sum,← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun i _ => hc i

private def count (P k : ℕ) :=
  (∑ i, (F.up k i).envelope P k) + (∑ i : Fin (m+1), (F.verify k i).envelope P k) +
  ∑ t : Fin (m+1), ∑ l : Fin (m+1), (F.grid k t l).envelope P k

private theorem distance_card (P k : ℕ) : Nat.card (F.AtDistance P k) ≤ 2^(4*F.count P k) := by
  rw [AtDistance,Nat.card_prod,Nat.card_prod,count,add_assoc,Nat.mul_add,pow_add,
    Nat.mul_add 4 _ (∑ t : Fin (m+1), ∑ l : Fin (m+1), (F.grid k t l).envelope P k),pow_add]
  refine Nat.mul_le_mul (combine fun i => (F.up k i).messages_card _ _ le_rfl)
    (Nat.mul_le_mul (combine fun i => (F.verify k i).messages_card _ _ le_rfl) ?_)
  exact combine fun t => combine fun l => (F.grid k t l).messages_card _ _ le_rfl

theorem messages_card (P : ℕ) :
    (Nat.card (F.Messages P) : ℝ) ≤ (2:ℝ)^(4 * (F.envelopeTables P).bits) := by
  have hc : Nat.card (F.Messages P) ≤ 2^(4 * ∑ k : Fin (Full.cap m), F.count P k) :=
    combine fun k => F.distance_card P k
  have ht : (∑ k : Fin (Full.cap m), F.count P k : ℕ) = ∑ k ∈ range (Full.cap m), F.count P k :=
    Fin.sum_univ_eq_sum_range _ _
  rw [ht] at hc
  have hcast : ((∑ k ∈ range (Full.cap m), F.count P k : ℕ) : ℝ) = (F.envelopeTables P).bits := by
    rw [Tables.bits,Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    simp only [count,Tables.atDistance,envelopeTables,Nat.cast_sum,Nat.cast_add]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((F.verify k i).envelope P k : ℝ))]
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      ∑ l : Fin (m+1), ((F.grid k t l).envelope P k : ℝ))]
    congr 1
    exact sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range
      (fun l => ((F.grid k t l).envelope P k : ℝ)) _
  rw [← hcast, ← Nat.cast_ofNat (R := ℝ) (n := 4), ← Nat.cast_mul, Real.rpow_natCast]
  exact_mod_cast hc

end AllocationFamily

open Lower Mixed

private theorem overhead_nonneg (P m b : ℕ) : 0 ≤ overhead P m b := by
  have hh : 0 ≤ logTwo (P + Full.cap m + 10 : ℝ) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) (Full.cap m)])
  unfold overhead seeds headers raw extras
  positivity

/-- This is the short-description branch of the allocation bound with
the actual cardinality of all the sparse message families. The exponent
d allows any constant number of copies and polynomial processing costs. -/
theorem sparse_size (a b d : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      ∀ (F : AllocationFamily (height a Q)) (S : ℕ),
      (S:ℝ) ≤ ((Nat.card (F.Messages (moment p n Q)) : ℝ) *
        (2:ℝ) ^ (logTwo N + overhead (moment p n Q) (height a Q) b))^d →
      (S:ℝ) ≤ (2:ℝ) ^ (C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := size_bound a b (c := Allocation.price) (G := 68) (d := 4*d)
    (by unfold Allocation.price; positivity) (by norm_num) (by positivity)
  refine ⟨C,?_⟩
  intro p n N Q hn hN hQ h F S hS
  apply hC p n N Q S hn hN hQ
  let P := moment p n Q
  refine Or.inr ⟨h,F.envelopeTables P,?_⟩
  have hh := overhead_nonneg P (height a Q) b
  have hL : 0 ≤ logTwo N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  apply hS.trans
  rw [show (4:ℝ)*d * _ = 4*(logTwo N + (F.envelopeTables P).bits +
    overhead P (height a Q) b) * d by ring, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul_of_nonneg_right (F.messages_card P) (by positivity :
    (0:ℝ) ≤ (2:ℝ) ^ (logTwo N + overhead P (height a Q) b))).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

end
end IntervalSums.Upper
