/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutEntry
public import IntervalSums.CutExtra
public import IntervalSums.CutIncidence
public import IntervalSums.CutReflect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 7. Lists of counters

The lists are fixed before the choice of events. For each nested family
a single entry per cut suffices, including both directions and all queries.
The charge counts failed equalities on the whole trace, with arbitrary
nonnegative prices. The exact length counts duplicate entries.
-/

namespace IntervalSums.CutLists
open CutEntry CutCounters CutLifetime CutReflect CutCharge Finset

variable {I : Type} [Fintype I] {k m h K n : ℕ}

noncomputable section

def extraRows (D : Data I k m h K) (E : Events h) (b : I → ℕ) (i : I) :=
  CutExtra.ever (E.atLevel (D.lev i)) (D.start i) (D.cap (D.lev i)) (D.accepts i) (b i)

def cost (D : Data I k m h K) (E : Events h) (a b : I → ℕ) (i : I) :=
  failures (D.cap (D.lev i)) (forward (a i) (p (E.atLevel (D.lev i))))
    (forward (a i) (fun j => D.proposed E j i)) (b i - a i)

theorem cost_le (D : Data I k m h K) (E : Events h) {a b : I → ℕ}
    (hs : ∀ i, D.start i = a i + 1) (hab : ∀ i, a i ≤ b i) (i : I) :
    cost D E a b i ≤ 2 * (extraRows D E b i).card := by
  have ha : 1 ≤ D.start i := by rw [hs]; omega
  have hm : D.start i - 1 = a i := by rw [hs]; omega
  have hh := CutExtra.failures_le_ever (X := fun j => D.proposed E j i)
    (P := D.accepts i) (K := D.cap (D.lev i)) (E := E.atLevel (D.lev i)) (b := b i)
    ha (hm ▸ hab i : D.start i - 1 ≤ b i)
    (fun v _ _ hj => D.accepts_mono i v hj)
    (by simp only [Data.proposed, if_neg (by omega : ¬ D.start i ≤ D.start i - 1)])
    (by
      intro j hj _
      change D.proposed E j i = _
      rw [Data.proposed, if_pos hj]
      exact CutOrdinal.selected_split _ _ _ _ _ (fun v _ hv _ => D.accepts_true i hv))
    (fun j _ _ => D.proposed_le E j i)
  rw [hm] at hh
  exact hh

theorem direction_bounds [DecidableEq I] (D : Data I k m h K) (E : Events h)
    {a b : I → ℕ} (hw : ∀ i, 1 ≤ D.w i) (hk : 0 < k)
    (hc : ∀ t ≤ h, 0 < D.cap t) (hs : ∀ i, D.start i = a i + 1)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (he : ∀ t ≤ h, ∀ v ∈ E.atLevel t, v ≤ n) :
    (direction D.start E.atLevel n D.cap (CutIncidence.sets D.lev (extraRows D E b))).Bounds
      (fun i => (D.w i : ℝ)) D.lev h K (1 / (k : ℝ)) (cost D E a b) := by
  apply CutIncidence.bounds hw hk D.levels hc D.caps he (cost_le D E hs hab)
  intro i v hv
  obtain ⟨j,haj,hjb,hx⟩ := CutExtra.mem_ever.mp hv
  obtain ⟨hv',hs',_,ho,hp⟩ := CutExtra.mem_extras.mp hx
  exact ⟨hv',hs',j,haj,hjb.trans (hbn i),ho,hp⟩

def weights (ω : I → ℝ) :=
  CutVector.copies (fun i => ω i / ∑ j, ω j)

theorem weights_le (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i) :
    ∑ i, weights ω i ≤ 2 * Fintype.card I := by
  have hw : 0 ≤ ∑ j, ω j := sum_nonneg fun j _ => hω j
  rcases hw.eq_or_lt with hz | hp
  · simp [weights, CutVector.copies, ← hz, two_mul]
  · have hh : ∑ i, ω i / (∑ j, ω j) = 1 := by rw [← sum_div, div_self hp.ne']
    have hh' := CutVector.copies_le (fun i => div_nonneg (hω i) hp.le) hh
    unfold weights
    exact_mod_cast hh'

def reverse (n : ℕ) (E : Events h) : Events h where
  atLevel t := flip n (E.atLevel t)
  nested t ht := flip_subset n (E.nested t ht)

def Bounded (n : ℕ) (E : Events h) : Prop :=
  ∀ t ≤ h, ∀ v ∈ E.atLevel t, 1 ≤ v ∧ v ≤ n

abbrev Pair (I : Type) := (I → ℕ) × (I → ℕ)

def errors (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (E : Events h) (z : ℕ → Pair I) (i : I) :=
  rowFailures (cap (lev i)) (p (E.atLevel (lev i))) (fun j => (z j).1 i)
    (fun j => (z j).2 i) (a i) (b i)

/-- The order of the quantifiers is essential. Every candidate is capped
and the list at cut j is fixed independently of E. Only the choice of
the entries z depends on E. -/
def ListGuarantee (n h B : ℕ) (ω : I → ℝ) (ρ : ℝ)
    (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ) (L : ℕ → List (Pair I)) : Prop :=
  (∀ j, (L j).length = 2 ^ B) ∧
  (∀ j, ∀ z ∈ L j, ∀ i, z.1 i ≤ cap (lev i) ∧ z.2 i ≤ cap (lev i)) ∧
  ∀ E : Events h, Bounded n E → ∃ z : ℕ → Pair I, (∀ j, z j ∈ L j) ∧
    ∑ i, ω i * (errors lev cap a b E z i : ℝ) ≤ ρ * ∑ i, ω i

/-- The witness in the list theorem is the decoder applied to the two
orientations of the interval family. -/
theorem lists_at_precision_explicit [Nonempty I] (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hk : 0 < k) (hρ : 24 * (1 / (k : ℝ)) * K ≤ ρ)
    (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hc : ∀ t ≤ h, 0 < cap t) (hK : ∀ t ≤ h, cap t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n) :
    let A : Data I k (Fintype.card I) h K :=
      ⟨weights ω, lev, fun i => a i + 1, cap, weights_le ω hω, hl, hK⟩
    let B : Data I k (Fintype.card I) h K :=
      ⟨weights ω, lev, fun i => (n-b i)+1, cap, weights_le ω hω, hl, hK⟩
    ListGuarantee n h (2*K * CutCode.rankBits k (Fintype.card I) h) ω ρ lev cap a b (lists A B n) := by
  classical
  intro A B
  refine ⟨length_lists A B n, ?_, ?_⟩
  · intro j z hz i
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨A.decode_le j 0 r i, B.decode_le (n-j) K r i⟩
  intro E he
  let F := reverse n E
  let z : ℕ → Pair I := fun j => (A.proposed E j, B.proposed F (n-j))
  refine ⟨z, fun j => pair_mem A B E F hk Fintype.card_pos
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) n j, ?_⟩
  have hw (i : I) : 1 ≤ weights ω i := le_max_left _ _
  have hf := direction_bounds A E hw hk hc (fun _ => rfl) hab hbn
    (fun t ht v hv => (he t ht v hv).2)
  have hg := direction_bounds B F (a := fun i => n-b i) (b := fun i => n-a i) hw hk hc
    (fun _ => rfl) (fun i => Nat.sub_le_sub_left (hab i) n) (fun _ => Nat.sub_le ..)
    (fun t ht v hv => (flip_bounds (he t ht) v hv).2)
  have eq (i : I) : errors lev cap a b E z i =
      cost A E a b i + cost B F (fun i => n-b i) (fun i => n-a i) i :=
    rowFailures_flip (cap (lev i)) (fun j => A.proposed E j i) (fun j => B.proposed F j i)
      (he (lev i) (hl i)) (hab i) (hbn i)
  simp_rw [eq]
  exact counter_price ω hω (by positivity) hρ hf hg

theorem lists_at_precision [Nonempty I] (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hk : 0 < k) (hρ : 24 * (1 / (k : ℝ)) * K ≤ ρ)
    (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hc : ∀ t ≤ h, 0 < cap t) (hK : ∀ t ≤ h, cap t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n) :
    ∃ L, ListGuarantee n h (2*K * CutCode.rankBits k (Fintype.card I) h) ω ρ lev cap a b L := by
  exact ⟨_, lists_at_precision_explicit ω hω hk hρ lev cap a b hl hc hK hab hbn⟩

/-- The arithmetic works for every positive integer denominator. Using
a ceiling avoids an additional rounding to a power of two. -/
theorem precision {ρ : ℝ} (hρ : 0 < ρ) (hK : 0 < K) :
    0 < ⌈24 * (K : ℝ) / ρ⌉₊ ∧ 24 * (1 / (⌈24 * (K : ℝ) / ρ⌉₊ : ℝ)) * K ≤ ρ := by
  let k := ⌈24 * (K : ℝ) / ρ⌉₊
  have ht := Nat.le_ceil (24 * (K : ℝ) / ρ)
  have hk : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) ht
  change 0 < k ∧ 24 * (1 / (k : ℝ)) * K ≤ ρ
  refine ⟨by exact_mod_cast hk, ?_⟩
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hk, mul_one, mul_comm ρ]
  exact (div_le_iff₀ hρ).mp ht

/-- Theorem 7 with the exact bit bound. The candidates are decoded from
fixed length strings in CutCode. No complexity hypothesis is required
for the existence, support or failure guarantees. -/
theorem counter_lists [Nonempty I] (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hρ : 0 < ρ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hc : ∀ t ≤ h, 0 < cap t) (hK : ∀ t ≤ h, cap t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n) :
    ∃ L, ListGuarantee n h
      (2*K * CutCode.rankBits ⌈24 * (K : ℝ) / ρ⌉₊ (Fintype.card I) h) ω ρ lev cap a b L := by
  obtain ⟨hk, hprec⟩ := precision hρ ((hc 0 (Nat.zero_le _)).trans_le (hK 0 (Nat.zero_le _)))
  exact lists_at_precision ω hω hk hprec lev cap a b hl hc hK hab hbn

end
end IntervalSums.CutLists
