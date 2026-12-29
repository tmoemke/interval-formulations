/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutStrideLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact event lists for the uniform branch

At every level keep the last K events through the cut. In the reverse
direction this gives the first K events after the same cut. Zero is
reserved for a missing event. Every pair of records belongs to the
list, even if the two parts cannot arise from the same event sequence.
Enforcing all counter tests will certify exact counts on any surviving
history. The actual events give a history on which every test passes.
-/

namespace IntervalSums.CutUniform
open CutLifetime CutReflect CutCounters CutLists CutStrideLists Finset

variable {I : Type} {n h K : ℕ}

/-- Slots per ordinal are padded to whole binary fields. -/
abbrev Record (n h K : ℕ) :=
  Fin (h+1) → Fin K → Fin (2 ^ (n.log2+1))

def bits (n h K : ℕ) := 2 * K * (h+1) * (n.log2+1)

theorem card_records (n h K : ℕ) :
    Fintype.card (Record n h K × Record n h K) = 2 ^ bits n h K := by
  simp only [Record, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← pow_mul, ← pow_add, bits]
  congr 1
  ring

/-- Count the stored slots strictly after cut a and truncate at the cap. -/
def decode (r : Record n h K) (t Q a : ℕ) : ℕ :=
  if ht : t ≤ h then
    min Q (∑ q ∈ range K, if hq : q < K then
      if a+1 ≤ (r ⟨t,Nat.lt_succ_of_le ht⟩ ⟨q,hq⟩).val then 1 else 0
      else 0)
  else 0

theorem decode_le (r : Record n h K) (t Q a : ℕ) : decode r t Q a ≤ Q := by
  unfold decode
  split
  · exact min_le_left ..
  · exact Nat.zero_le _

noncomputable section

/-- The levels may have unrelated event sets. A record is needed only
at cuts j ≤ n. Beyond the last cut we keep the final record. -/
def history (n h K : ℕ) (E : ℕ → Finset ℕ) (j : ℕ) : Record n h K :=
  fun t q => ⟨location (E t.val) (min j n) q.val,
    lt_of_le_of_lt ((location_le ..).trans (min_le_right ..)) (Nat.lt_log2_self (n := n))⟩

theorem decode_history (E : ℕ → Finset ℕ) {t a j Q : ℕ}
    (ht : t ≤ h) (hQ : Q ≤ K) (ha : a ≤ j) (hj : j ≤ n) :
    decode (history n h K E j) t Q a = CutCounters.count Q (p (E t)) a j := by
  rw [decode, dif_pos ht]
  have hw : p (E t) j - p (E t) a = (window (E t) (a+1) j).card :=
    CutExtra.window_diff (E t) (Nat.succ_pos a) ha
  have hs := count_positions (E t) j K (Nat.succ_pos a)
  have hm (x : ℕ) : min Q x = min Q (min K x) := by
    rw [← min_assoc, min_eq_left hQ]
  rw [CutCounters.count, hw]
  refine Eq.trans ?_ (hm _).symm
  rw [← hs]
  apply congrArg (min Q)
  refine sum_congr rfl fun q hq => ?_
  simp only [dif_pos (mem_range.mp hq), history, min_eq_left hj]

theorem forward_pass (E : ℕ → Finset ℕ) {t a b Q : ℕ}
    (ht : t ≤ h) (hQ : Q ≤ K) (hab : a ≤ b) (hbn : b ≤ n) :
    failures Q (forward a (p (E t)))
      (forward a (fun j => decode (history n h K E j) t Q a)) (b-a) = 0 := by
  rw [failures_zero_iff_count _ (forward_mono a (p_mono _))]
  intro j hj
  exact decode_history E ht hQ (Nat.le_add_right a j) (by omega)

/-- The left and right ranks are both tested against the corresponding
start in their own reading direction. -/
def entry (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (r : Record n h K × Record n h K) : Pair I :=
  (fun i => decode r.1 (lev i) (cap (lev i)) (a i),
   fun i => decode r.2 (lev i) (cap (lev i)) (n-b i))

/-- All records can be listed before choosing either the events or the cut. -/
def candidates (n h K : ℕ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ) :=
  (univ : Finset (Record n h K × Record n h K)).toList.map (entry lev cap a b)

theorem length_candidates (n h K : ℕ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ) :
    (candidates n h K lev cap a b).length = 2 ^ bits n h K := by
  rw [candidates, List.length_map, length_toList, card_univ, card_records]

theorem candidates_le (n h K : ℕ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (x : Pair I) (hx : x ∈ candidates n h K lev cap a b) (i : I) :
    x.1 i ≤ cap (lev i) ∧ x.2 i ≤ cap (lev i) := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨decode_le ..,decode_le ..⟩

def exactTrace (n h K : ℕ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (E : ℕ → Finset ℕ) (j : ℕ) : Pair I :=
  entry lev cap a b (history n h K E j, history n h K (flip n ∘ E) (n-j))

theorem exactTrace_mem (n h K : ℕ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (E : ℕ → Finset ℕ) (j : ℕ) :
    exactTrace n h K lev cap a b E j ∈ candidates n h K lev cap a b :=
  List.mem_map.mpr ⟨_, by simp, rfl⟩

theorem exactTrace_pass (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (E : ℕ → Finset ℕ) (i : I) (hl : lev i ≤ h) (hc : cap (lev i) ≤ K)
    (hab : a i ≤ b i) (hbn : b i ≤ n)
    (he : ∀ v ∈ E (lev i), 1 ≤ v ∧ v ≤ n) :
    let z := exactTrace n h K lev cap a b E
    rowFailures (cap (lev i)) (p (E (lev i))) (fun j => (z j).1 i)
      (fun j => (z j).2 i) (a i) (b i) = 0 := by
  let A j := decode (history n h K E j) (lev i) (cap (lev i)) (a i)
  let B j := decode (history n h K (flip n ∘ E) j) (lev i) (cap (lev i)) (n-b i)
  change rowFailures _ _ A (fun j => B (n-j)) _ _ = 0
  rw [rowFailures_flip _ A B he hab hbn, Nat.add_eq_zero_iff]
  exact ⟨forward_pass E hl hc hab hbn,
    forward_pass (flip n ∘ E) hl hc (Nat.sub_le_sub_left hab n) (Nat.sub_le n (a i))⟩

/-- A common list at every cut works for all prefixes respecting the
slot bounds. Each query has zero failures on the witnessing trace. -/
def Guarantee (n B : ℕ) (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (g s : ℕ → ℕ) (L : ℕ → List (Pair I)) : Prop :=
  (∀ j, (L j).length = 2 ^ B) ∧
  (∀ j, ∀ z ∈ L j, ∀ i, z.1 i ≤ cap (lev i) ∧ z.2 i ≤ cap (lev i)) ∧
  ∀ r : ℕ → ℕ, Nondecreasing r → r 0 = 0 →
    (∀ j < n, r (j+1) - r j ≤ g (j+1) - g j) →
    ∃ z : ℕ → Pair I, (∀ j, z j ∈ L j) ∧ ∀ i, strideErrors lev cap a b s r z i = 0

/-- All strides are allowed, even without divisibility between levels.
The two records of a witness refer to the same set of expanded slots. -/
theorem all_strides (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hc : ∀ t ≤ h, cap t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g : ℕ → ℕ) (hg : Nondecreasing g) (hg0 : g 0 = 0) :
    ∃ L, ∀ s : ℕ → ℕ, Guarantee n (bits (g n) h K) lev cap a b g s L := by
  let L := candidates (g n) h K lev cap (g ∘ a) (g ∘ b)
  have hcand := candidates_le (g n) h K lev cap (g ∘ a) (g ∘ b)
  refine ⟨fun _ => L, fun s => ⟨fun _ => length_candidates .., fun _ => hcand, ?_⟩⟩
  intro r hr hr0 hsize
  let E t := strideEvents g r n (s t)
  let z := exactTrace (g n) h K lev cap (g ∘ a) (g ∘ b) E
  have hz (j : ℕ) : z j ∈ L := exactTrace_mem ..
  refine ⟨z ∘ g, fun j => hz (g j), fun i => Nat.eq_zero_of_le_zero ?_⟩
  have he := strideFailures (A := fun j => (z j).1 i) (B := fun j => (z j).2 i)
    (K := cap (lev i)) hg hg0 hr hr0 hsize (s (lev i)) (hab i) (hbn i)
    (fun j _ _ => hcand _ (hz (g j)) i)
  exact he.trans_eq (exactTrace_pass lev cap (g ∘ a) (g ∘ b) E i (hl i) (hc _ (hl i))
    (hg (hab i)) (hg (hbn i)) (strideEvents_bounds g r n (s (lev i))))

/-- The uniform branch for the dyadic counters uses 2^l ordinal
positions per level and direction, regardless of the scale of a row. -/
theorem dyadic_lists (lev : I → ℕ) (l : ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g : ℕ → ℕ) (hg : StrictMono g) (hg0 : g 0 = 0) :
    ∃ L, Guarantee n (bits (g n) h (2^l)) lev (fun t => 2^min t l) a b g
      (fun t => 2^(t-l)) L := by
  obtain ⟨L,hL⟩ := all_strides lev (fun t => 2 ^ min t l) a b hl
    (fun t _ => (CutVector.dyadic_caps t l).2) hab hbn g (fun _ _ hle => hg.monotone hle) hg0
  exact ⟨L,hL _⟩

end
end IntervalSums.CutUniform
