/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Scanning the directional records at a physical tag -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Words.Dimensions Words.Threshold Upper.NamedKey.GridFit
open TurnRead.Physical.Direct

variable {m M h l f z : ι → ℕ} {t u : (i : ι) → Fin (n i+1)}
    {s v : (i : ι) → Span (n i)} {d : (i : ι) → Fin (Full.cap (m i))}
    {T : ι → ℕ → ℚ} {q : (i : ι) → Fin (2^Full.cap (m i))}

open Finset

abbrev flag (a : Bool) := [a]
abbrev choice := Catalog.opt flag

def term (H m h : ℕ) (u : Fin (2^Full.cap m)) (b : Bool) (k : ℕ) : ℚ :=
  if Shift.Records H h (Full.cap m) (u.val * 2^h) b k then k else 0

theorem lookup_sum (H m h : ℕ) (u : Fin (2^Full.cap m)) (b : Bool) :
    ∑ k ∈ range (Full.cap m), term H m h u b k =
      ((Raw.lookup H m h u b).val:ℚ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold Raw.lookup
  dsimp only
  split
  · rename_i e
    let a := univ.filter (fun k : Fin (Full.cap m) =>
      Shift.Records H h (Full.cap m) (u.val * 2^h) b k.val)
    have hu := (mem_filter.mp (a.min'_mem e)).2
    rw [sum_eq_single (a.min' e)]
    · exact if_pos hu
    · intro z _ hne
      exact if_neg (fun ht => hne (Fin.ext (Shift.Records.unique ht hu)))
    · simp
  · rename_i e
    refine Eq.trans (sum_eq_zero (fun k _ => ?_)) (by simp [Upper.NamedKey.PatternRoles.singleton])
    exact if_neg (fun ht => e ⟨k,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)

theorem lookup_pt (b : Bool) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hh : PT R x (fun i => ticks (h i)))
    (hq : PT R x (fun i => ticks (q i).val)) :
    PT R x (fun i => ticks (Raw.lookup (H i) (m i) (h i) (q i) b).val) := by
  have hc := Catalog.cap_pt hm
  let ix := fun j : StepIndex (fun i => List.range (Full.cap (m i))) => j.1
  have v := (Words.Lists.range_pt hc).localInput
  have r := PT.shiftRecord b (v.right.comp (hH.countNat.pull ix))
    (v.right.comp (hh.countNat.pull ix)) (v.right.comp (hc.countNat.pull ix))
    (v.right.comp (hq.countNat.pull ix)) v.left
  have g := hc.sumRange (fun i => term (H i) (m i) (h i) (q i) b)
    (r.decRat v.left.countNat.natRat (PT.const r.input (ratField 0)))
  exact (g.floorRat.eq (z := fun i => field (Raw.lookup (H i) (m i) (h i) (q i) b).val)
    (by intro i; simp only [lookup_sum,Nat.floor_natCast])).ticksNat
    (hc.count_bound.mono (fun _ => (Fin.isLt _).le))

variable {sel : ι → Bool → Option Bool}

theorem distance_pt (b : Bool) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hh : PT R x (fun i => ticks (h i)))
    (hq : PT R x (fun i => ticks (q i).val))
    (hs : PT R x (fun i => choice (sel i b))) :
    PT R x (fun i => ticks (Raw.distance (H i) (m i) (h i) (q i) (sel i) b).val) := by

  have h := hs.same (PT.const hs.input (choice (some true)))
  exact (h.ite (lookup_pt b hH hm hh hq) (PT.const hs.input (ticks 0))).eq (by
    intro i
    dsimp only [Raw.distance]
    rcases sel i b with _ | (_|_) <;> rfl)

theorem minimum {a b : ι → ℕ} (ha : PT R x (fun i => ticks (a i)))
    (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ticks (min (a i) (b i))) :=
  (ha.countNat.minNat hb.countNat).ticksNat
    (ha.count_bound.mono (fun _ => Nat.min_le_left _ _))

theorem bands_pt (hH : PT R x (fun i => ticks (H i))) (hm : PT R x (fun i => ticks (m i)))
    (hh : PT R x (fun i => ticks (h i))) (hq : PT R x (fun i => ticks (q i).val))
    (hs : ∀ b, PT R x (fun i => choice (sel i b))) :
    PT R x (fun i => ticks (Raw.bands (H i) (m i) (h i) (q i) (sel i))) := by
  have t := fun b => tick_sub hm (Catalog.half_pt (distance_pt (sel := sel) b hH hm hh hq (hs b)))
  exact minimum (t false) (t true)

end IntervalSums.Machine.Single
