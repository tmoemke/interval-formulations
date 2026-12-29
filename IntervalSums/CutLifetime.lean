/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCharge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The K latest events at a cut

Positions and cuts are natural numbers. The ordinal q is zero-based, so
the latest event has ordinal zero and an event remains live exactly when
its ordinal is below the cap. The numeric location uses zero for absence.
An optional location distinguishes absence even for streams containing
an event at zero.

The last live cuts supply the two lifetime hypotheses in the charge
bound. All statements apply unchanged to reflected event positions.
-/

namespace IntervalSums.CutLifetime
open Finset
noncomputable section

variable {E F : Finset ℕ} {a b j m n q r v K : ℕ}

/-- Events in the closed interval [a,j]. -/
def window (E : Finset ℕ) (a j : ℕ) :=
  E.filter fun z => a ≤ z ∧ z ≤ j

/-- Number of events strictly after v and at or before j. -/
def ordinal (E : Finset ℕ) (v j : ℕ) :=
  (E.filter fun z => v < z ∧ z ≤ j).card

@[simp] theorem ordinal_self (E : Finset ℕ) (v : ℕ) : ordinal E v v = 0 := by
  simp [ordinal, show ∀ z, ¬ (v < z ∧ z ≤ v) by omega]

theorem ordinal_mono (E : Finset ℕ) (v : ℕ) (h : j ≤ m) :
    ordinal E v j ≤ ordinal E v m := by
  apply card_le_card
  intro z hz
  obtain ⟨he,hv,hj⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨he,hv,hj.trans h⟩

theorem ordinal_eq (E : Finset ℕ) (v j : ℕ) :
    ordinal E v j = (window E (v+1) j).card := rfl

theorem window_mono (hE : E ⊆ F) (ha : b ≤ a) (hj : j ≤ m) :
    window E a j ⊆ window F b m := by
  intro z hz
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hE he,ha.trans h₁,h₂.trans hj⟩

theorem window_card (hv : v ∈ E) (hj : v ≤ j) :
    (window E v j).card = ordinal E v j + 1 := by
  have he : window E v j = insert v (window E (v+1) j) := by
    ext z
    by_cases hz : z = v
    · simp [window, hz, hv, hj]
    · simp only [window, mem_filter, mem_insert, hz, false_or]
      have h : v ≤ z ↔ v + 1 ≤ z := by omega
      rw [h]
  rw [he, card_insert_of_notMem (by simp [window]), ordinal_eq]

/-- At which cuts is v among the K most recent events? -/
def liveCuts (E : Finset ℕ) (n K v : ℕ) :=
  (range (n+1)).filter fun j => v ≤ j ∧ ordinal E v j < K

def lastCut (E : Finset ℕ) (n K v : ℕ) : ℕ :=
  if h : (liveCuts E n K v).Nonempty then (liveCuts E n K v).max' h else v

theorem mem_liveCuts :
    j ∈ liveCuts E n K v ↔ v ≤ j ∧ j ≤ n ∧ ordinal E v j < K := by
  simp only [liveCuts, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

theorem lastCut_spec (E : Finset ℕ) (hv : v ≤ n) (hk : 0 < K) :
    v ≤ lastCut E n K v ∧ lastCut E n K v ≤ n ∧ ordinal E v (lastCut E n K v) < K := by
  have hs : (liveCuts E n K v).Nonempty :=
    ⟨v, mem_liveCuts.mpr ⟨le_rfl, hv, by simpa using hk⟩⟩
  rw [lastCut, dif_pos hs]
  exact mem_liveCuts.mp (max'_mem _ _)

/-- The lifetime is an interval including both endpoints. -/
theorem lifetime_iff (E : Finset ℕ) (hv : v ≤ n) (hk : 0 < K) (j : ℕ) :
    v ≤ j ∧ j ≤ lastCut E n K v ↔ v ≤ j ∧ j ≤ n ∧ ordinal E v j < K := by
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨_,hn,ho⟩ := lastCut_spec E hv hk
    exact ⟨ha,hb.trans hn,(ordinal_mono _ _ hb).trans_lt ho⟩
  · intro h
    have hj := mem_liveCuts.mpr h
    rw [lastCut, dif_pos (show (liveCuts E n K v).Nonempty from ⟨j,hj⟩)]
    exact ⟨h.1, le_max' _ _ hj⟩

theorem live_through (E : Finset ℕ) (hv : v ≤ j) (hj : j ≤ n) (hk : 0 < K) :
    j ≤ lastCut E n K v ↔ ordinal E v j < K := by
  simpa only [hv, hj, true_and] using lifetime_iff E (hv.trans hj) hk j

theorem lastCut_before_next (E : Finset ℕ) (hv : v ≤ n) (hk : 0 < K)
    (hn : lastCut E n K v < n) : K ≤ ordinal E v (lastCut E n K v + 1) := by
  have h := (lastCut_spec E hv hk).1
  exact le_of_not_gt fun hlt =>
    Nat.not_succ_le_self _ ((live_through E (h.trans (Nat.le_succ _)) hn hk).mpr hlt)

/-- A cut a is at most the location of ordinal q if at least q+1 events
in the prefix are at a or later. -/
def candidates (E : Finset ℕ) (j q : ℕ) :=
  (range (j+1)).filter fun a => q < (window E a j).card

def present (E : Finset ℕ) (j q : ℕ) : Prop :=
  q < (window E 0 j).card

instance (E : Finset ℕ) (j q : ℕ) : Decidable (present E j q) :=
  inferInstanceAs (Decidable (q < (window E 0 j).card))

def location (E : Finset ℕ) (j q : ℕ) : ℕ :=
  if h : (candidates E j q).Nonempty then (candidates E j q).max' h else 0

def recent (E : Finset ℕ) (j q : ℕ) : Option ℕ :=
  if present E j q then some (location E j q) else none

theorem mem_candidates : a ∈ candidates E j q ↔ q < (window E a j).card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le q |>.trans_lt h)
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h₁.trans h₂)),h⟩

theorem present_iff : present E j q ↔ (candidates E j q).Nonempty := by
  refine ⟨fun h => ⟨0,mem_candidates.mpr h⟩, ?_⟩
  rintro ⟨a,ha⟩
  exact (mem_candidates.mp ha).trans_le
    (card_le_card (window_mono (Subset.refl _) (Nat.zero_le _) le_rfl))

theorem absent_zero (h : ¬ present E j q) : location E j q = 0 := by
  rw [location, dif_neg (mt present_iff.mpr h)]

theorem location_le (E : Finset ℕ) (j q : ℕ) : location E j q ≤ j := by
  unfold location
  split
  · next h => exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (max'_mem _ h)).1)
  · exact Nat.zero_le _

theorem location_mem_candidates (h : present E j q) :
    location E j q ∈ candidates E j q := by
  rw [location, dif_pos (present_iff.mp h)]
  exact max'_mem _ _

theorem location_threshold :
    present E j q ∧ a ≤ location E j q ↔ q < (window E a j).card := by
  constructor
  · rintro ⟨hp,ha⟩
    exact (mem_candidates.mp (location_mem_candidates hp)).trans_le
      (card_le_card (window_mono (Subset.refl _) ha le_rfl))
  · intro h
    have ha := mem_candidates.mpr h
    have hs : (candidates E j q).Nonempty := ⟨a,ha⟩
    rw [location, dif_pos hs]
    exact ⟨present_iff.mpr hs, le_max' _ _ ha⟩


theorem location_threshold_pos (ha : 0 < a) :
    a ≤ location E j q ↔ q < (window E a j).card := by
  rw [← location_threshold]
  refine ⟨fun h => ⟨?_,h⟩, And.right⟩
  by_contra hp
  rw [absent_zero hp] at h
  exact ha.not_ge h

theorem location_spec (h : present E j q) :
    location E j q ∈ E ∧ ordinal E (location E j q) j = q := by
  let v := location E j q
  have hv : v ≤ j := location_le ..
  have hu : q < (window E v j).card :=
    location_threshold.mp ⟨h,le_rfl⟩
  have hl : ordinal E v j ≤ q := by
    rw [ordinal_eq]
    exact le_of_not_gt fun hlt => Nat.not_succ_le_self v (location_threshold.mpr hlt).2
  have hvE : v ∈ E := by
    by_contra hm
    have he : window E v j = window E (v+1) j := by
      ext z
      by_cases hz : z = v
      · simp [window, hz, hm]
      · simp only [window, mem_filter, show v ≤ z ↔ v + 1 ≤ z by omega]
    rw [he] at hu
    exact hl.not_gt hu
  rw [window_card hvE hv] at hu
  exact ⟨hvE,le_antisymm hl (Nat.le_of_lt_succ hu)⟩

theorem ordinal_location (hv : v ∈ E) (hj : v ≤ j) :
    present E j (ordinal E v j) ∧ location E j (ordinal E v j) = v := by
  have h := location_threshold.mpr
    (show ordinal E v j < (window E v j).card by rw [window_card hv hj]; omega)
  refine ⟨h.1, le_antisymm ?_ h.2⟩
  by_contra! hlt
  have hnext := location_threshold.mp ⟨h.1, show v+1 ≤ _ from hlt⟩
  exact (Nat.lt_irrefl _ hnext)

@[simp] theorem recent_none :
    recent E j q = none ↔ (window E 0 j).card ≤ q := by
  simp [recent, present]

theorem recent_some :
    recent E j q = some v ↔ v ∈ E ∧ v ≤ j ∧ ordinal E v j = q := by
  constructor
  · intro h
    unfold recent at h
    split at h
    · next hp =>
        obtain rfl := Option.some.inj h
        obtain ⟨he,hq⟩ := location_spec hp
        exact ⟨he,location_le ..,hq⟩
    · contradiction
  · rintro ⟨hv,hj,rfl⟩
    obtain ⟨hp,he⟩ := ordinal_location hv hj
    rw [recent, if_pos hp, he]

/-- Passing to a subset of events can only move the same ordinal left.
For a fixed stream, going to a later cut can only move it right.
Increasing the ordinal moves it left. -/
theorem location_mono (hE : E ⊆ F) (hj : j ≤ m) (hq : r ≤ q) :
    location E j q ≤ location F m r := by
  by_cases hp : present E j q
  · have h := mem_candidates.mp (location_mem_candidates hp)
    exact (location_threshold.mpr ((hq.trans_lt h).trans_le
      (card_le_card (window_mono hE le_rfl hj)))).2
  · rw [absent_zero hp]
    exact Nat.zero_le _

theorem nested_locations (events : ℕ → Finset ℕ) {t : ℕ}
    (h : events (t+1) ⊆ events t) (j q : ℕ) :
    location (events (t+1)) j q ≤ location (events t) j q :=
  location_mono h le_rfl le_rfl

/-- Each live event has exactly one ordinal below the cap. -/
theorem lifetime_recent (hv : v ∈ E) (hn : v ≤ n) (hk : 0 < K) (hj : j ≤ n) :
    (v ≤ j ∧ j ≤ lastCut E n K v) ↔ ∃ q < K, recent E j q = some v := by
  rw [lifetime_iff E hn hk]
  constructor
  · rintro ⟨h,_,ho⟩
    exact ⟨_,ho,recent_some.mpr ⟨hv,h,rfl⟩⟩
  · rintro ⟨q,hq,he⟩
    obtain ⟨_,hvj,hord⟩ := recent_some.mp he
    exact ⟨hvj,hj,hord.trans_lt hq⟩

/-- Testing the first K ordinal positions against a positive start
computes the exact capped count, including the event at the start. -/
theorem count_positions (E : Finset ℕ) (j K : ℕ) (ha : 0 < a) :
    (∑ q ∈ range K, if a ≤ location E j q then 1 else 0) =
      min K (window E a j).card := by
  have h : (range K).filter (fun q => a ≤ location E j q) =
      range (min K (window E a j).card) := by
    ext q
    simp only [mem_filter, mem_range, location_threshold_pos ha, lt_min_iff]
  rw [← card_filter, h, card_range]

/-- Identity used in comparing the mass gaps of adjacent levels. -/
theorem gap_nested {I : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (level start : I → ℕ) (events : ℕ → Finset ℕ) {t : ℕ}
    (h : events (t+1) ⊆ events t) (j q : ℕ) :
    CutCharge.mass w level start t j -
      CutCharge.mass w level start t (location (events t) j q) ≤
    2 * (CutCharge.mass w level start (t+1) j -
      CutCharge.mass w level start (t+1) (location (events (t+1)) j q)) :=
  CutCharge.gap_next hw level start t (nested_locations events h j q) (location_le ..)

section Charges
open CutCharge

/-- The extra sets will be computed from the rounded threshold at the
last live cut. Lifetime data depend only on the stream, horizon and caps. -/
def direction {I : Type} (start : I → ℕ) (events : ℕ → Finset ℕ) (n : ℕ)
    (cap : ℕ → ℕ) (extra : ℕ → ℕ → Finset I) : Direction I where
  start := start
  events := events
  lastCut t v := lastCut (events t) n (cap t) v
  extra := extra

variable {I : Type} {start : I → ℕ} {events : ℕ → Finset ℕ}
    {cap : ℕ → ℕ} {extra : ℕ → ℕ → Finset I} {h : ℕ}

/-- The two witnesses required by the direction-level charge theorem. -/
theorem lifetime_bounds (start : I → ℕ) (extra : ℕ → ℕ → Finset I)
    (hn : ∀ t ≤ h, ∀ v ∈ events t, v ≤ n) (hc : ∀ t ≤ h, 0 < cap t) :
    let D := direction start events n cap extra
    (∀ t ≤ h, ∀ v ∈ D.events t, v ≤ D.lastCut t v) ∧
    (∀ t ≤ h, ∀ v ∈ D.events t,
      ((D.events t).filter fun z => v < z ∧ z ≤ D.lastCut t v).card < cap t) := by
  intro D
  exact ⟨fun t ht v hv => (lastCut_spec _ (hn t ht v hv) (hc t ht)).1,
    fun t ht v hv => (lastCut_spec _ (hn t ht v hv) (hc t ht)).2.2⟩

theorem bounds_of_thresholds [Fintype I] [DecidableEq I] {w : I → ℝ}
    {level : I → ℕ} {lam : ℝ} {f : I → ℕ}
    (hw : ∀ i, 1 ≤ w i) (hlam : 0 ≤ lam) (R : ℕ → ℕ → ℝ)
    (hn : ∀ t ≤ h, ∀ v ∈ events t, v ≤ n)
    (hc : ∀ t ≤ h, 0 < cap t) (hcap : ∀ t ≤ h, cap t ≤ K)
    (hi : ∀ t ≤ h, ∀ v ∈ events t, ∀ i ∈ extra t v,
      level i = t ∧ v < start i ∧ start i ≤ lastCut (events t) n (cap t) v ∧
        CutCharge.mass w level start t (start i) ≤ R t v)
    (hr : ∀ t ≤ h, ∀ v ∈ events t,
      let D := direction start events n cap extra
      1 ≤ D.gap w level t v →
        R t v - CutCharge.mass w level start t v ≤ lam * D.gap w level t v)
    (htests : ∀ i, f i ≤ 2 * (direction start events n cap extra).incidences h i) :
    (direction start events n cap extra).Bounds w level h K lam f := by
  obtain ⟨hlast,hlife⟩ := lifetime_bounds start extra hn hc
  exact Direction.bounds_of_thresholds _ hw hlam cap R hcap hlast hlife hi hr htests

end Charges
end
end IntervalSums.CutLifetime
