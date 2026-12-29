/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalSite
public import IntervalSums.UniformRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering raw answers in a compressed site column

The compressed record gives a cut rather than a full comparison
number for each marked leaf. Evaluating the coordinate at that cut
recovers precisely the answer of the full record.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Comparison Comparison.Pivot.Band Anchor.Subdivision
  Upper Upper.NamedKey.GridFit Flow Decorated Flow.TreeGram.Automaton

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℚ) (r : Fin (n+1)) (h l o : ℕ)
    {m : ℕ} (d : Fin (IntervalSums.Full.cap m)) (M L f : ℕ) (c : Slice.Rational.Cell)

local notation "TreeLabel" => Decor P X δ H E (TurnRead.rules k)
local notation "Stage" => Seed (U M d.val) (pos_U M d.val)
local notation "Root" => PhysicalHeader.mk L f c.real

def restore (e : Origin.SmallRaw n d M Root) : Origin.RawColumns d M Root :=
  (e.1.map (fun v => ⟨v.1,fun i =>
    let p : LeafName (perfect (m-d.val/2)).size (D M d.val) f × Fin (n+2) := v.2 i
    (p.1,Slice.Rational.raw (Slice.Rational.follow c p.1.path)
      (p.1.bits L) L (T p.2.val))⟩),e.2)

theorem restore_eq (e : Origin.SmallRaw n d M Root) :
    restore T d M L f c e = Origin.restoreRaw (fun i => (T i:ℝ)) e := by
  simp only [restore,Origin.restoreRaw,Origin.restoreLetter,
    Slice.Rational.raw_eq,Slice.Rational.follow_eq]

variable (i j p q : ℕ) {H₀ : PhysicalHeader}

@[macro_inline] def smallBelow (hh : computedHeader T i j p q d M = H₀) (t : Stage)
    (e : Origin.SmallRaw n d M H₀) : Test TreeLabel :=
  let f := rootDepth T i j p q
  compiled T r h l o d M (Anchor.localBits (D M d.val)) f (rootCell (T i) f)
    t (restore T d M (Anchor.localBits (D M d.val)) f (rootCell (T i) f)
      (hh.symm ▸ e : Origin.SmallRaw n d M (computedHeader T i j p q d M)))

theorem smallBelow_eq (hh : computedHeader T i j p q d M = H₀) (t : Stage)
    (e : Origin.SmallRaw n d M H₀) {F : ℕ → ℝ} (hT : ∀ i, (T i:ℝ) = F i) :
    smallBelow (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      T r h l o d M i j p q hh t e = readerBelow F r h l o t (Origin.restoreRaw F e) := by
  subst H₀
  dsimp only [smallBelow]
  rw [compiled_eq,restore_eq,← funext hT]

end IntervalSums.Signed.Gram.Raw
