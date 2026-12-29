/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MultiLabels
public import IntervalSums.LabelTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Pairwise label error on the actual threshold requests

At one rank, the two single tails and the joint tail can all be read
from the same request. Their combination gives the mismatch probability
at that rank. Summing needs no coupling of the requests at different ranks.
-/
namespace IntervalSums.Labels.Multi
open Finset Flow Classical
noncomputable section

variable {P I : Type} {q : I → ℕ} {ord : P → P → Prop} {allows : Finset P → Prop}
    (T : Thresholds ord q) (M : Family ord allows) {i j : I}

/-- Clamping extends the notation at both endpoints of the cut range. -/
def level (q : I → ℕ) (i : I) (n : ℕ) : Fin (q i + 1) :=
  ⟨min n (q i),Nat.lt_succ_of_le (min_le_right _ _)⟩

def pairCut (q : I → ℕ) (i j : I) (a b : ℕ) : Cut q :=
  fun l => if l = i then level q l a else if l = j then level q l b else 0

def bit (i : I) (n : ℕ) (x : Label q) : ℝ :=
  if (level q i n).val ≤ (x i).val then 1 else 0

def probe (i : I) (n : ℕ) := T.value i (level q i n)

theorem probe_eq (i : I) {n : ℕ} (hn : 0 < n) (hu : n < q i) (x : P → ℝ) :
    probe T i n x = if x (T.key i n hn hu) ≤ T.cut i then 1 else 0 := by
  simp [probe,Thresholds.value,Thresholds.read,level,min_eq_left hu.le,hn,hu,hn.ne']

private theorem binary_avg {X : Type} (L : Law X) (f g : X → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1) :
    L.avg (fun x => |f x - g x|) =
      L.avg f + L.avg g - (L.avg (fun x => f x * g x) + L.avg (fun x => f x * g x)) := by
  rw [← Law.avg_add,← Law.avg_add,← Law.avg_sub]
  apply Law.avg_congr
  intro u _
  rcases hf (L.draw u) with h|h <;> rcases hg (L.draw u) with e|e <;> norm_num [h,e]

private theorem bit_binary (i : I) (n : ℕ) (x : Label q) :
    bit i n x = 0 ∨ bit i n x = 1 := by unfold bit; split <;> simp

private theorem probe_binary (i : I) (n : ℕ) (x : P → ℝ) :
    probe T i n x = 0 ∨ probe T i n x = 1 := by
  unfold probe Thresholds.value
  split
  · simp
  cases h : T.read i (level q i n) with
  | none => simp
  | some p => simp; exact lt_or_ge _ _

variable [Fintype I]

private theorem prod_pair (hij : i ≠ j) (a b : ℕ)
    (f : ∀ l, Fin (q l + 1) → ℝ) (hz : ∀ l, f l 0 = 1) :
    (∏ l, f l (pairCut q i j a b l)) = f i (level q i a) * f j (level q j b) := by
  rw [← prod_subset (subset_univ ({i,j} : Finset I)) (by
    intro l _ hl
    simp only [mem_insert,mem_singleton,not_or] at hl
    simp [pairCut,hl.1,hl.2,hz])]
  simp [pairCut,hij,hij.symm]

theorem mem_pair (hij : i ≠ j) (a b : ℕ) (p : P) :
    p ∈ T.tests.keys (pairCut q i j a b) ↔
      T.read i (level q i a) = some p ∨ T.read j (level q j b) = some p := by
  rw [TestSystem.mem_keys]
  constructor
  · rintro ⟨l,hl⟩
    by_cases hi : l = i
    · subst l
      exact Or.inl (by simpa [pairCut,Thresholds.tests] using hl)
    by_cases hj : l = j
    · subst l
      exact Or.inr (by simpa [pairCut,Thresholds.tests,hi] using hl)
    simp [pairCut,hi,hj,Thresholds.tests,Thresholds.read] at hl
  · rintro (h|h)
    · exact ⟨i,by simp [pairCut,Thresholds.tests,h]⟩
    · exact ⟨j,by simp [pairCut,hij.symm,Thresholds.tests,h]⟩

def pairKeys (i j : I) (n : ℕ) := T.tests.keys (pairCut q i j n n)

/-- An interior rank requests precisely the two tested keys. They can coincide. -/
theorem pairKeys_eq (hij : i ≠ j) {n : ℕ} (hn : 0 < n) (hi : n < q i) (hj : n < q j) :
    pairKeys T i j n = {T.key i n hn hi,T.key j n hn hj} := by
  ext p
  rw [pairKeys,mem_pair T hij]
  simp [Thresholds.read,level,min_eq_left hi.le,min_eq_left hj.le,hn,hi,hj,eq_comm]

variable {V : Law (Label q)} (hfit : Fits T allows) (hm : moments V = momentAt T M)
include hfit hm

/-- Two arbitrary tail cuts can be read on any allowed request containing their keys. -/
theorem pair_moment (hij : i ≠ j) (a b : ℕ) {K : Finset P} (hk : allows K)
    (sub : T.tests.keys (pairCut q i j a b) ⊆ K) :
    V.avg (fun x => bit i a x * bit j b x) =
      (M.μ K).avg (fun x => probe T i a x * probe T j b x) := by
  have he := (congrFun hm (pairCut q i j a b)).trans
    (momentAt_eq T M _ sub (allowed_keys T hfit _) hk)
  refine Eq.trans ?_ (he.trans ?_)
  · apply V.avg_congr
    intro u _
    exact (prod_pair hij a b
      (fun l n => if n.val ≤ (V.draw u l).val then 1 else 0) (by simp)).symm
  · apply Law.avg_congr
    intro u _
    exact prod_pair hij a b (fun l n => T.value l n ((M.μ K).draw u))
      (by simp [Thresholds.value])

/-- The expected discrepancy at one threshold is read on a single local law. -/
theorem bit_mismatch (hij : i ≠ j) (n : ℕ) {K : Finset P}
    (hk : allows K) (sub : pairKeys T i j n ⊆ K) :
    V.avg (fun x => |bit i n x - bit j n x|) =
      (M.μ K).avg (fun x => |probe T i n x - probe T j n x|) := by
  have ha := pair_moment T M hfit hm hij n 0 hk (by
    intro p hp
    apply sub
    rw [pairKeys,mem_pair T hij]
    rw [mem_pair T hij] at hp
    rcases hp with he|he
    · exact Or.inl he
    · simp [Thresholds.read,level] at he)
  have hb := pair_moment T M hfit hm hij 0 n hk (by
    intro p hp
    apply sub
    rw [pairKeys,mem_pair T hij]
    rw [mem_pair T hij] at hp
    rcases hp with he|he
    · simp [Thresholds.read,level] at he
    · exact Or.inr he)
  have hz (l : I) (x : Label q) : bit l 0 x = 1 := by simp [bit,level]
  have ho (l : I) (x : P → ℝ) : probe T l 0 x = 1 := by simp [probe,Thresholds.value,level]
  simp only [hz,ho,mul_one,one_mul] at ha hb
  rw [binary_avg V _ _ (bit_binary i n) (bit_binary j n),
    binary_avg (M.μ K) _ _ (probe_binary T i n) (probe_binary T j n),
    ha,hb,pair_moment T M hfit hm hij n n hk sub]

/-- Every rank may use its own enlarged request, for example to retain side information. -/
theorem mean_mismatch_on (hij : i ≠ j) (he : q i = q j) (K : ℕ → Finset P)
    (hk : ∀ n ∈ Ico 1 (q i), allows (K n))
    (sub : ∀ n ∈ Ico 1 (q i), pairKeys T i j n ⊆ K n) :
    V.avg (fun x => |((x i).val : ℝ) - (x j).val|) =
      ∑ n ∈ Ico 1 (q i), (M.μ (K n)).avg (fun x => |probe T i n x - probe T j n x|) := by
  rw [Labels.mean_mismatch V (fun x => (x i).val) (fun x => (x j).val) (q i - 1)
    (by intro x; change (x i).val ≤ q i - 1; have := (x i).isLt; omega) (by intro x; change (x j).val ≤ q i - 1; have := (x j).isLt; omega)]
  apply sum_bij (fun n _ => n+1)
  · intro n hn
    simp only [mem_range] at hn
    rw [mem_Ico]
    omega
  · intro n _ m _ h
    omega
  · intro n hn
    rw [mem_Ico] at hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro n hn
    rw [mem_range] at hn
    have hu : n+1 < q i := by omega
    have hv : n+1 < q j := by omega
    have h : n+1 ∈ Ico 1 (q i) := mem_Ico.mpr ⟨by omega,hu⟩
    refine Eq.trans ?_ (bit_mismatch T M hfit hm hij (n+1) (hk _ h) (sub _ h))
    apply Law.avg_congr
    intro u _
    simp [test,bit,level,min_eq_left hu.le,min_eq_left hv.le]

/-- In particular, only the true pair marginals at the interior ranks are needed. -/
theorem mean_mismatch (hij : i ≠ j) (he : q i = q j) :
    V.avg (fun x => |((x i).val : ℝ) - (x j).val|) =
      ∑ n ∈ Ico 1 (q i), (M.μ (pairKeys T i j n)).avg
        (fun x => |probe T i n x - probe T j n x|) :=
  mean_mismatch_on T M hfit hm hij he _ (fun _ _ => allowed_keys T hfit _) (fun _ _ => Subset.refl _)

end
end IntervalSums.Labels.Multi
