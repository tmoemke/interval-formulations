/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The rational data for one physical gate -/
namespace IntervalSums.Machine.Single
open Words.Dimensions Words.Threshold Signed.Gram Upper.NamedKey.GridFit
open Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n m M f a l r u s j t b v : ι → ℕ} {x : ι → Tape}
    {d : (i : ι) → Fin (Full.cap (m i))} {T : ι → ℕ → ℚ}
    {w : (i : ι) → Guess.OptionAt (n i) (f i)}

def Coordinates (R : ι → ℕ) (x : ι → Tape) (T : ι → ℕ → ℚ) : Prop :=
  ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : κ → ℕ), PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => ticks (j i)) →
    PT (R ∘ ix) y (fun i => ratField (T (ix i) (j i)))

theorem Coordinates.read (h : Coordinates R x T) (hj : PT R x (fun i => ticks (j i))) :
    PT R x (fun i => ratField (T i (j i))) := h id x j (PT.id hj.input) hj

theorem Coordinates.move {κ : Type} {y : κ → Tape} (h : Coordinates R x T)
    (ix : κ → ι) (hy : PT (R ∘ ix) y (x ∘ ix)) :
    Coordinates (R ∘ ix) y (T ∘ ix) :=
  fun k _ _ hu => h (ix ∘ k) _ _ (hu.comp (hy.pull k))

theorem Coordinates.depth (h : Coordinates R x T) (hl : PT R x (fun i => ticks (l i)))
    (hu : PT R x (fun i => ticks (u i))) (hr : PT R x (fun i => ticks (r i)))
    (hs : PT R x (fun i => ticks (s i))) :
    PT R x (fun i => ticks (Raw.rootDepth (T i) (l i) (u i) (r i) (s i))) :=
  (((h.read hu).subRat (h.read hl)).maxRat ((h.read hs).subRat (h.read hr))).ceilRat.tickClog

theorem Coordinates.root (h : Coordinates R x T) (hl : PT R x (fun i => ticks (l i)))
    (hf : PT R x (fun i => ticks (f i))) :
    PT R x (fun i => Cells.code (Raw.rootCell (T i (l i)) (f i))) :=
  (((h.read hl).divRat (Cells.two_pt hf)).floorRat.natRat.mulRat (Cells.two_pt hf)).pair
    (Cells.two_pt (tick_add hf (b := fun _ => 1) (PT.const hf.input _)))

theorem Cells.chosen_pt {c : ι → Cell} {q z g : ι → ℚ}
    (hw : PT R x (fun i => Guess.key (n i) (f i) (w i)))
    (hM : PT R x (fun i => field (M i))) (ha : PT R x (fun i => ticks (a i)))
    (hf : PT R x (fun i => ticks (f i))) (hg : PT R x (fun i => ratField (g i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hq : PT R x (fun i => ratField (q i)))
    (hb : PT R x (fun i => ticks (b i))) (hj : PT R x (fun i => ticks (j i)))
    (hz : PT R x (fun i => ratField (z i))) (hbi : ∀ i, b i < n i) (hji : ∀ i, j i < n i)

    (hpow : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => ratField (gate (M i) (a i) (f i) (g i) (c i)
      (w i).val.1 (w i).val.2.1 (w i).val.2.2 (q i) (b i) (j i) (z i))) := by
  have hp := Guess.route_pt hw
  unfold Guess.key Guess.seq pairKey Guess.encode at hw
  have hsets (i) := Finset.mem_product.mp (Finset.mem_product.mp (w i).property).2
  have hs := Guess.card_pt hw.right.left (fun i => Finset.mem_powerset.mp (hsets i).1)
  have ht := Guess.card_pt hw.right.right (fun i => Finset.mem_powerset.mp (hsets i).2)
  exact gate_pt hM ha hf hg hc hp hs ht hq hb hj hz
    (Guess.member_pt hw.right.left hb hbi) (Guess.member_pt hw.right.left hj hji)
    (Guess.member_pt hw.right.right hj hji)
    (hpow.mono (fun i => Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ (Guess.path_lt _))))

end IntervalSums.Machine.Single
