/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSiteReader
public import IntervalSums.GramLeafBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Integral weights for joint columns and site records
-/
namespace IntervalSums.Flow.TreeGram.Bits
open Automaton Decorated

theorem tensor {T Q R : Type} {A : Automaton T Q} {B : Automaton T R}
    (a : Bits A) (b : Bits B) : Bits (A.tensor B) :=
  ⟨fun t _ => (a.leaf t _).mul (b.leaf t _),
   fun t _ _ => (a.unary t _ _).mul (b.unary t _ _),
   fun t _ _ _ => (a.split t _ _ _).mul (b.split t _ _ _),
   fun _ => (a.final _).mul (b.final _)⟩

theorem blockAt {n H D K k : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    (turn : B → Fin (2^k)) (t : Fin (n+1)) (h : ℕ) {g : ℕ → ℕ → Fin (2^K) → ℚ}
    (hg : ∀ l r i, Bit (g l r i)) :
    Bits (Automaton.blockAt (P := P) (X := X) (δ := δ) (H := H) (D := D) (W := W)
      turn t h g) := by
  apply additive
  intro v
  unfold endpointPrice priceAt
  dsimp only
  split
  · exact Bit.zero
  split
  · exact hg _ _ _
  exact Bit.zero

end IntervalSums.Flow.TreeGram.Bits

namespace IntervalSums.Signed.Gram
open Classical Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Comparison Comparison.Pivot.Band Anchor.Subdivision Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions TurnRead.Physical.Direct

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {m M : ℕ} {d : Fin (Full.cap m)} {H₀ : PhysicalHeader}

theorem Raw.readerBelow_bits (T : ℕ → ℝ) (r : Fin (n+1)) (h l o : ℕ)
    (t : Comparison.Seed (U M d.val) (pos_U M d.val)) (j : Origin.RawColumns d M H₀) :
    Bits (readerBelow (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      T r h l o t j).read := by
  rcases j with ⟨_|u,_|v⟩
  all_goals try exact Bits.constant Bit.zero
  rw [readerBelow]
  apply Bits.tensor
  · dsimp only [test,Slice.Marking.readerBelow]
    apply Bits.sumOf
    intro w
    apply Bits.scale
    · apply Bits.markBatch
      intro _ _ _
      exact Bit.indicator _
    exact Bit.indicator _
  exact Slice.Row.readerBelow_bits v t T r h l o

namespace Incidence

theorem reader_bits {B : Type} {W : Rules B} (G : Site n H m) (turn : B → Fin (2^k)) :
    Bits (reader (P := P) (X := X) (δ := δ) (D := E) (W := W) G turn) := by
  rw [reader]
  apply Bits.tensor
  · apply Bits.blockAt
    exact fun _ _ _ => Bit.indicator _
  apply Bits.tensor <;> apply Bits.blockAt <;> exact fun _ _ _ => Bit.indicator _

theorem siteTest_bits [Fintype I] (m M : ℕ) (D : Heights n I H) (e : SiteColumns m M D) :
    Bits (siteTest (P := P) (X := X) (δ := δ) (E := E) (k := k) m M D e).read := by
  rw [siteTest]
  apply Bits.tensor
  · exact reader_bits e.1 id
  exact Raw.readerBelow_bits (D.T e.1.h.val) e.1.lo e.1.h.val 0 0 e.2.1 e.2.2

end Incidence
end IntervalSums.Signed.Gram
