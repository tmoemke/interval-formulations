import IntervalSums.GramEnumerateRaw
import IntervalSums.GramRationalSite
import IntervalSums.GramRationalSupplement
import IntervalSums.GramFeeReader

/-!
# Listing literal site records for the two physical alphabets
-/
namespace IntervalSums.Signed.Gram.Incidence
open TurnRead.Physical.Direct Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H : ℕ} {I : Type} [Fintype I] (m M : ℕ) (D : Heights n I H)
    (T : ℕ → ℕ → ℚ) (hT : ∀ h i, (T h i:ℝ) = D.T h i)

def siteFintype : Fintype (SiteColumns m M D) := by
  letI : ∀ G : Site n H m, Fintype (G.Stage M × Origin.RawColumns G.d M (G.Header D M)) :=
    fun G => by
      letI := Raw.rawAt G.d M (T G.h.val) G.lo.val (G.hi.val+1)
        G.left.val (G.right.val+1) rfl (siteHeader_eq m M D T hT G)
      infer_instance
  infer_instance

def siteEq : DecidableEq (SiteColumns m M D) := by
  letI : ∀ G : Site n H m, DecidableEq (G.Stage M × Origin.RawColumns G.d M (G.Header D M)) :=
    fun G => by
      rw [← siteHeader_eq m M D T hT G]
      let f := Raw.rootDepth (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      letI := Raw.rawEq G.d M (Anchor.localBits (Upper.D M G.d.val)) f
        (Raw.rootCell (T G.h.val G.lo.val) f)
      infer_instance
  infer_instance

def smallSiteFintype : Fintype (SmallSites m M D) := by
  letI : ∀ G : Site n H m, Fintype (G.Stage M × Origin.SmallRaw n G.d M (G.Header D M)) :=
    fun G => by
      letI := Raw.smallAt G.d M (T G.h.val) G.lo.val (G.hi.val+1)
        G.left.val (G.right.val+1) rfl (siteHeader_eq m M D T hT G) n
      infer_instance
  infer_instance

def smallSiteEq : DecidableEq (SmallSites m M D) := by
  letI : ∀ G : Site n H m, DecidableEq (G.Stage M × Origin.SmallRaw n G.d M (G.Header D M)) :=
    fun G => by
      rw [← siteHeader_eq m M D T hT G]
      let f := Raw.rootDepth (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      letI := Raw.smallEq G.d M (Anchor.localBits (Upper.D M G.d.val)) f
        (Raw.rootCell (T G.h.val G.lo.val) f) n
      infer_instance
  infer_instance

end IntervalSums.Signed.Gram.Incidence
