/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldCompiled
public import IntervalSums.MachineYieldOrders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The cut-indexed version of the record reader -/
namespace IntervalSums.Machine.Yield
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram TurnRead.Physical.Direct Single Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n H D k m M h : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {G : (i : ι) → Site (n i) (H i) (m i)}
    {t : (i : ι) → Fin (n i+1)}

local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper.NamedKey.GridFit Anchor.Subdivision Comparison.Pivot.Band
variable {d d₀ : (i : ι) → Fin (Full.cap (m i))} {H₀ : ι → Upper.PhysicalHeader}
    {c : ι → Slice.Rational.Cell} {T : ι → ℕ → ℚ} {s v : (i : ι) → Span (n i)}
    {seed : (i : ι) → Comparison.Seed (Upper.U (M i) (d i).val) (pos_U (M i) (d i).val)}
    {f L : ι → ℕ} {small : Bool}

set_option quotPrecheck false
local notation "stage" => fun i : ι => (GramLP.seeds (Upper.U (M i) (d i).val) (pos_U (M i) (d i).val)).code


theorem rawReady
    {e : (i : ι) → Origin.RawColumns (d₀ i) (M i) (H₀ i)}
    (a : ∀ i, d i = d₀ i) (b : ∀ i, root (T i) (s i) (v i) (d i) (M i) = H₀ i)
    (hk : PT R x (fun i => ticks (k i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hd : PT R x (fun i => ticks (d i).val))
    (hT : Coordinates R x T) (hs : PT R x (fun i => span (s i)))
    (hv : PT R x (fun i => span (v i)))
    (hq : PT R x (fun i => (stage) i (seed i))) (he : PT R x (fun i => rawKey (e i)))
    (hr : Room R m M small) (hb : Bound R (fun i => 2^(Literal.depth (T i) (s i) (v i)+1))) :
    Single.Ready R x (label) (fun i => Raw.rationalBelow (T i) (t i) (h i) 0 0
      (d i) (M i) (s i).1.val ((s i).2.val+1) (v i).1.val ((v i).2.val+1)
      (b i) (seed i) ((a i).symm ▸ e i : Origin.RawColumns (d i) (M i) (H₀ i))) := by
  have hL := Gate.localBits_pt (GramLP.d_pt hM hd)
  have hf := hT.levels hs hv
  have hc := hT.root hs.left hf
  have z := he.eq (fun i => rawCast (a i) (b i) (e i))
  exact compiled (t := t) (seed := seed) hk ht hh hm hM hd hL hf hc hT hq
    z hr hb

theorem shortReady
    {e : (i : ι) → Origin.SmallRaw (n i) (d i) (M i) (H₀ i)}
    (b : ∀ i, root (T i) (s i) (v i) (d i) (M i) = H₀ i)
    (hk : PT R x (fun i => ticks (k i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hd : PT R x (fun i => ticks (d i).val))
    (hT : Coordinates R x T) (hs : PT R x (fun i => span (s i)))
    (hv : PT R x (fun i => span (v i)))
    (hq : PT R x (fun i => (stage) i (seed i))) (he : PT R x (fun i => shortKey (e i)))
    (hr : Room R m M small) (hb : Bound R (fun i => 2^(Literal.depth (T i) (s i) (v i)+1))) :
    Single.Ready R x (label) (fun i => Raw.smallBelow (T i) (t i) (h i) 0 0
      (d i) (M i) (s i).1.val ((s i).2.val+1) (v i).1.val ((v i).2.val+1)
      (b i) (seed i) (e i)) := by
  have hL := Gate.localBits_pt (GramLP.d_pt hM hd)
  have hf := hT.levels hs hv
  have hc := hT.root hs.left hf
  have z := he.eq (fun i => shortCast (b i) (e i))
  exact compiled (t := t) (seed := seed) hk ht hh hm hM hd hL hf hc hT hq
    (restore (d := d) (M := M) (n := n) hT hL hf hc z hb) hr hb

end
end IntervalSums.Machine.Yield
