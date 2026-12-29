/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalPanel
public import IntervalSums.GramRationalRow
public import IntervalSums.GramRationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An executable joint reader for one physical source

Only the rational root, the refinement budget and the rational
coordinates enter computation. Proofs identifying the rational
and physical headers serve solely to reindex the column.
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
local notation "a" => (m-d.val/2)
local notation "Stage" => Seed (U M d.val) (pos_U M d.val)
local notation "Column" => Origin.RawColumns d M (PhysicalHeader.mk L f c.real)

def compiled (t : Stage) (j : Column) : Test TreeLabel :=
  let p : Option (Slice.Marking a (D M d.val) L f) := j.1
  let q : Option (Slice.Row a (D M d.val) L f c.real (2^a) 0 (U M d.val)) := j.2
  match p, q with
  | some u, some v =>
      (Slice.Rational.Panel.reader u c T r h l o).both
        (Slice.Rational.Transcript.reader c v t T r h l o)
  | _, _ => Test.fixed 0

theorem compiled_eq (t : Stage) (j : Column) :
    compiled (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      T r h l o d M L f c t j = readerBelow (fun i => (T i:ℝ)) r h l o t j := by
  rcases j with ⟨_|u,_|v⟩
  all_goals try rfl
  dsimp only [compiled,readerBelow]
  rw [Slice.Rational.Panel.reader_eq,Slice.Rational.Transcript.reader_eq]

noncomputable def computedHeader (T : ℕ → ℚ) (i j p q : ℕ)
    (d : Fin (IntervalSums.Full.cap m)) (M : ℕ) : PhysicalHeader :=
  let f := rootDepth T i j p q
  ⟨Anchor.localBits (D M d.val),f,(rootCell (T i) f).real⟩

theorem computedHeader_eq (i j p q : ℕ) {F : ℕ → ℝ} (hT : ∀ i, (T i:ℝ) = F i) :
    computedHeader T i j p q d M =
      (ShortHeader.absolute M (d,0,0) (F i) (F j)
        (max (F j - F i) (F q - F p))).physical M := by
  simp only [computedHeader,rootDepth,Enumerate.dyadic_eq,Rat.cast_max,Rat.cast_sub,
    rootCell_eq,hT]
  rfl

variable (i j p q : ℕ) {H₀ : PhysicalHeader}

@[macro_inline] def rationalBelow (hh : computedHeader T i j p q d M = H₀) (t : Stage)
    (e : Origin.RawColumns d M H₀) : Test TreeLabel :=
  let f := rootDepth T i j p q
  compiled T r h l o d M (Anchor.localBits (D M d.val)) f (rootCell (T i) f)
    t (hh.symm ▸ e : Origin.RawColumns d M (computedHeader T i j p q d M))

theorem rationalBelow_eq (hh : computedHeader T i j p q d M = H₀) (t : Stage)
    (e : Origin.RawColumns d M H₀) {F : ℕ → ℝ} (hT : ∀ i, (T i:ℝ) = F i) :
    rationalBelow (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      T r h l o d M i j p q hh t e = readerBelow F r h l o t e := by
  subst H₀
  rw [← funext hT]
  exact compiled_eq T r h l o d M (Anchor.localBits (D M d.val)) (rootDepth T i j p q)
    (rootCell (T i) (rootDepth T i j p q)) t e

end IntervalSums.Signed.Gram.Raw
