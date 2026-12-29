/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePoints
public import IntervalSums.MachineSinglePanelKey
public import IntervalSums.GramRationalSmall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Restoring two raw answers from compressed cut indices -/
namespace IntervalSums.Machine.Single
open Comparison.Pivot.Band Anchor.Subdivision
open Catalog

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n a D d f m M : ι → ℕ} {x : ι → Tape}

theorem optUpdate {A B : ι → Type} {e : (i : ι) → A i → Tape}
    {g : (i : ι) → B i → Tape} {v : (i : ι) → Option (A i)}
    (h : PT R x (fun i => opt (e i) (v i))) (u : (i : ι) → A i → B i)
    (step : ∀ {κ : Type} (ix : κ → ι) (w : (i : κ) → A (ix i)),
      PT (R ∘ ix) (x ∘ ix) (fun i => e (ix i) (w i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => g (ix i) (u (ix i) (w i)))) :
    PT R x (fun i => opt (g i) ((v i).map (u i))) := by
  apply h.byOption
  · intro κ ix eq
    exact (PT.const (h.input.pull ix) [false]).eq (by intro i; simp [eq,opt])
  intro κ ix w eq hw
  exact ((PT.const hw.input [true]).append (step ix w hw)).eq (by intro i; simp [eq,opt])

variable {T : ι → ℕ → ℚ} {c : ι → Slice.Rational.Cell}
    {W : (i : ι) → Σ K : {K : Finset (Fin (perfect (a i)).size) // K.card ≤ 2},
      ↥K.val → LeafName (perfect (a i)).size (D i) (f i) × Fin (n i)}

def value {n z D f : ℕ} (T : ℕ → ℚ) (d : ℕ) (c : Slice.Rational.Cell)
    (w : LeafName z D f × Fin n) :=
  (w.1,Slice.Rational.raw (Slice.Rational.follow c w.1.path) (w.1.bits d) d (T w.2.val))

theorem restoreMark (hT : Coordinates R x T) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hw : PT R x (fun i => Physical.small (W i))) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => Physical.marking
      (⟨(W i).1,fun j => value (T i) (d i) (c i) ((W i).2 j)⟩ :
        Slice.Marking (a i) (D i) (d i) (f i))) := by
  unfold Physical.small vec at hw
  unfold Physical.marking vec
  apply hw.left.pair
  apply hw.right.tabulate
  let ix := fun j : Axis (fun i => (perfect (a i)).size) => j.1
  let k := atAxis (fun i => (perfect (a i)).size)
  have y := hw.right.localInput
  have t := optUpdate (g := fun j => pairKey Physical.leaf (fun v => field v.val)) y.left
    (fun j => value (T (ix j)) (d (ix j)) (c (ix j))) (by
      intro κ l v hv
      let z := ix ∘ l
      have hy := y.right.pull l
      unfold pairKey Catalog.fin at hv
      exact hv.left.pair (Names.raw_pt (hy.comp (hd.pull z)) (hy.comp (hf.pull z))
        (hy.comp (hc.pull z)) hv.left (hT z _ _ hy hv.right) (hb.pull z)))

  exact t.eq (by
    intro j
    dsimp only [ix]
    split <;> simp)

open Upper.NamedKey.GridFit Signed.Gram

theorem restore_pt {b : (i : ι) → Fin (Full.cap (m i))}
    {v : (i : ι) → Origin.SmallRaw (n i) (b i) (M i) ⟨d i,f i,(c i).real⟩}
    (hT : Coordinates R x T) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hv : PT R x (fun i => opt Physical.small (v i).1))
    (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => opt Physical.marking
      (Raw.restore (T i) (b i) (M i) (d i) (f i) (c i) (v i)).1) := by
  apply optUpdate hv
  intro κ ix u hu
  exact restoreMark (hT.move ix (PT.id hu.input)) (hd.pull ix) (hf.pull ix)
    (hc.pull ix) hu (hb.pull ix)

end IntervalSums.Machine.Single
