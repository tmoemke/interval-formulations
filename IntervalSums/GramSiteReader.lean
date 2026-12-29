/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRawReader
public import IntervalSums.GramSite
public import IntervalSums.PacketSignedSiteRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a signed site record

The incidence test checks the four endpoints before a joint
observation at the source. Its single underlying block can thus
be addressed at the left endpoint even on a shared derivation.
-/
namespace IntervalSums.Signed.Gram.Incidence
open Classical Finset Flow Decorated Flow.TreeGram.Automaton Anchor.Subdivision
  TurnRead.Physical.Direct Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (m M : ℕ) (D : Heights n I H)

def siteTest (e : SiteColumns m M D) : Test (Decor P X δ H E (TurnRead.rules k)) :=
  (test (reader e.1 id)).both
    (Raw.readerBelow (D.T e.1.h.val) e.1.lo e.1.h.val 0 0 e.2.1 e.2.2)

private theorem data_z {Ω : Type} (R : Ω → RankData n H) (G : Site n H m) (ω : G.Support R) :
    (G.data D M R ω).z = coords ((R ω.val).block G.h.val (G.src (R ω.val)))
      (m-G.d.val/2) (D.T G.h.val) := by
  let s : PhysicalSeeds m M := Classical.choice inferInstance
  exact congrArg (fun B : Origin M Unit G.d => B.z ()) (G.point D M R ω s)

variable {x : Flow.Tree (Decor P X δ H E (TurnRead.rules k))} {Ω : Type}

theorem siteTest_value (R : Ω → RankData n H) (ω : Ω)
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = (R ω).r i) (hk : Full.cap m ≤ k)
    (e : SiteColumns m M D) :
    ((siteTest m M D e).eval x : ℝ) = siteRecords m M D R ω e := by
  rcases e with ⟨G,t,j⟩
  rw [siteTest,Test.eval_both,Rat.cast_mul]
  have hg := reader_value G id hx hr (TurnRead.carries k) hk
  change ((test (reader G id)).eval x : ℝ) = _ at hg
  rw [siteRecords,Site.row]
  dsimp only
  rw [hg,Site.flag]
  split
  · next hr' =>
    rw [one_mul]
    refine Raw.readerAt_value (D.T G.h.val) G.lo G.h.val
      (Origin.join (G.data D M R) t) ⟨ω,hr'⟩ j hx hr G.h.isLt.le ?_
      (data_z m M D R G ⟨ω,hr'⟩)
    exact (Nat.sub_le _ _).trans ((show m ≤ Full.cap m by unfold Full.cap; omega).trans hk)
  rw [zero_mul]

theorem siteTest_states (e : SiteColumns m M D) :
    (siteTest (P := P) (X := X) (δ := δ) (E := E) (k := k)
      m M D e).states ≤ 2 ^ (6*2^m + 15) := by
  rw [siteTest,Test.states_both]
  refine (Nat.mul_le_mul (le_refl 8) (Raw.readerBelow_states (P := P) (X := X) (δ := δ)
    (H := H) (E := E) (k := k) (D.T e.1.h.val) e.1.lo e.1.h.val 0 0 e.2.1 e.2.2)).trans ?_
  rw [show 8 = 2^3 from rfl,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end
end IntervalSums.Signed.Gram.Incidence
