/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformFamilyTest
public import IntervalSums.CatalogueLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift slacks for the compressed table

The shift is averaged out of the LP columns. The directional shift
slacks are unchanged by compression.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Compact (m : ℕ) (D C : Type) := C ⊕ D × Bool × Fin (Full.cap m)

variable {n H P r e : ℕ} {S A I D J C : Type} [Fintype A]
    (X : Instance n A S I D) (m : ℕ)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (M : AcceptedWord X × Fin (2^H) → C → ℝ)

def compactRecords (ω : AcceptedWord X) : Compact m D C → ℝ :=
  Sum.elim (averaged (ShiftRows.weights H) M ω)
    (fun z => ShiftRows.slack (fun x => a x z.1) H (h z.1) (Full.cap m) ω z.2)

omit [Fintype A] in
theorem compact_nonneg (hm : ∀ ω c, 0 ≤ M ω c) (ω : AcceptedWord X) (c : Compact m D C) :
    0 ≤ compactRecords X m a h M ω c := by
  cases c with
  | inl c => exact averaged_nonneg _ _ (ShiftRows.nonneg H) hm ω c
  | inr d => exact ShiftRows.slack_nonneg (fun x => a x d.1) (h d.1) ω d.2

theorem compact_positive (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (ho : ∀ c, Observable M (fun ω => B.records ω c))
    {p : AcceptedWord X → ℝ} (hp : Positive p (compactRecords X m a h M)) :
    Positive p (records X B a h) := by
  rintro (c|c)
  · exact average_test (ShiftRows.weights H) M (ho c) p (fun u => hp (.inl u))
  exact hp (.inr c)

end
end IntervalSums.Upper.NamedKey.Program
