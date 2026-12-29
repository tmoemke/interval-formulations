/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalReader
public import IntervalSums.GramSiteBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the site test from a rational coordinate table

The genuine site header enters only the type of the input record.
The rational implementation computes all header fields from its
four physical cut positions.
-/
namespace IntervalSums.Signed.Gram.Incidence
open Finset Flow Decorated Flow.TreeGram.Automaton
  TurnRead.Physical.Direct Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (m M : ℕ) (D : Heights n I H)
    (T : ℕ → ℕ → ℚ) (hT : ∀ h i, (T h i:ℝ) = D.T h i)

include hT in
theorem siteHeader_eq (G : Site n H m) :
    Raw.computedHeader (T G.h.val) G.lo.val (G.hi.val+1)
      G.left.val (G.right.val+1) G.d M = G.Header D M :=
  Raw.computedHeader_eq (T G.h.val) G.d M _ _ _ _ (hT G.h.val)

include hT in
@[macro_inline] def rationalSite (e : SiteColumns m M D) : Test (Decor P X δ H E (TurnRead.rules k)) :=
  let G := e.1
  (test (reader G id)).both
    (Raw.rationalBelow (T G.h.val) G.lo G.h.val 0 0 G.d M
      G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      (siteHeader_eq m M D T hT G) e.2.1 e.2.2)

include hT in
theorem rationalSite_eq (e : SiteColumns m M D) :
    rationalSite (P := P) (X := X) (δ := δ) (E := E) (k := k)
      m M D T hT e = siteTest m M D e := by
  dsimp only [rationalSite,siteTest]
  rw [Raw.rationalBelow_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hT _)]

end IntervalSums.Signed.Gram.Incidence
