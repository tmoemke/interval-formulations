/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the input tables

The algorithm computes the height and all transformed entries from
rational inputs. An equality of dependent records identifies the result
with the tables in the correctness proof.
-/
namespace IntervalSums.Enumerate
open Scale.Rational

structure Prepared (n : ℕ) (I A : Type) where
  H : ℕ
  X : Fin n → A → ℕ
  L : Levels I H

variable {n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}

theorem Prepared.ext {a b : Prepared n I A}
    (hH : a.H = b.H) (hX : a.X = b.X)
    (hs : ∀ i, a.L.scale i = b.L.scale i)
    (hh : ∀ i, a.L.height i = b.L.height i) : a = b := by
  obtain ⟨H,X,⟨s,h,_,_,_,_⟩⟩ := a
  obtain ⟨H',X',⟨s',h',_,_,_,_⟩⟩ := b
  dsimp only at hH hX hs hh
  cases hH
  cases hX
  cases funext hs
  cases funext hh
  rfl

namespace Data
variable [Fintype I] [Nonempty I] (d : Data P) (ε : ℚ) (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)

def prepared (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) : Prepared n I A where
  H := (d.table ε q).height
  X := d.units ε q
  L := {
    scale := fun i => d.sizes ε q i
    height := d.heights ε q
    height_le := by
      obtain ⟨U,h,_,_,hh⟩ := d.reduce ε q hn he he'
      intro i
      rw [h,hh]
      exact (Scale.levels P U).height_le i
    pos := by
      obtain ⟨U,_,_,hs,_⟩ := d.reduce ε q hn he he'
      intro i
      rw [hs]
      exact (Scale.levels P U).pos i
    upper := by
      obtain ⟨U,_,_,hs,hh⟩ := d.reduce ε q hn he he'
      intro i
      rw [hs,hh]
      exact (Scale.levels P U).upper i
    lower := by
      obtain ⟨U,_,_,hs,hh⟩ := d.reduce ε q hn he he'
      intro i
      rw [hs,hh]
      exact (Scale.levels P U).lower i }

theorem prepared_eq :
    ∃ U : Scale.Reduction n (Scale.scales P) ((ε:ℝ)/2),
      d.prepared ε q hn he he' =
        (⟨U.H,Ordinary.integerTable P U,Scale.levels P U⟩ : Prepared n I A) := by
  obtain ⟨U,hH,hX,hs,hh⟩ := d.reduce ε q hn he he'
  exact ⟨U,Prepared.ext hH hX hs hh⟩

def prices (w : Z → ℚ) : PriceData P (d.prepared ε q hn he he').L (fun z => w z) where
  level z := d.heights ε q (d.index z)
  cuts := d.cuts
  weight := w
  scale z := d.sizes ε q (d.index z)
  score := d.score
  level_eq := by
    funext z
    rw [d.index_eq]
    rfl
  cuts_eq := d.cuts_eq
  weight_eq := rfl
  scale_eq z := by
    rw [d.index_eq]
    rfl
  score_eq := d.score_eq

end Data
end IntervalSums.Enumerate

