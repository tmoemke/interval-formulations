import IntervalSums.GramEnumerateSlotList
import IntervalSums.GramEnumerateCompressed
import IntervalSums.GramEnumerateDirect

/-!
# Ordering raw records and their site indices
-/
namespace IntervalSums.Enumerate.Flat
open Upper Upper.NamedKey Upper.NamedKey.GridFit Anchor.Subdivision
  Anchor.Subdivision.Slice.Rational.Record TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m : ℕ}

instance (n H m : ℕ) : Flat (Site n H m) :=
  lift (fun G => (G.h,G.dir,G.d,G.lo,G.hi,G.left,G.right)) (by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ he
    simpa [and_assoc] using he)


def raw (d : Fin (IntervalSums.Full.cap m)) (M : ℕ) (L f : ℕ) (c : Slice.Rational.Cell) :
    Flat (Origin.RawColumns d M ⟨L,f,c.real⟩) := by
  change Flat (Option (Answers (m-d.val/2) (D M d.val) f (2^L)) ×
    Option (Slice.Row (m-d.val/2) (D M d.val) L f c.real (2^(m-d.val/2)) 0 (U M d.val)))
  infer_instance

def small (n : ℕ) (d : Fin (IntervalSums.Full.cap m)) (M : ℕ) (L f : ℕ) (c : Slice.Rational.Cell) :
    Flat (Origin.SmallRaw n d M ⟨L,f,c.real⟩) := by
  change Flat (Option (Answers (m-d.val/2) (D M d.val) f (n+2)) ×
    Option (Slice.Row (m-d.val/2) (D M d.val) L f c.real (2^(m-d.val/2)) 0 (U M d.val)))
  infer_instance

end IntervalSums.Enumerate.Flat

namespace IntervalSums.Signed.Gram.Incidence
open TurnRead.Physical.Direct Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Enumerate

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H : ℕ} {I : Type} [Fintype I] (m M : ℕ) (D : Heights n I H)
    (T : ℕ → ℕ → ℚ) (hT : ∀ h i, (T h i:ℝ) = D.T h i)

def siteKey (G : Site n H m) : Flat (Origin.RawColumns G.d M (G.Header D M)) := by
  rw [← siteHeader_eq m M D T hT G]
  let f := Raw.rootDepth (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
  exact Flat.raw G.d M (Anchor.localBits (Upper.D M G.d.val)) f
    (Raw.rootCell (T G.h.val G.lo.val) f)

def siteList : List (SiteColumns m M D) :=
  letI := siteFintype m M D T hT
  letI := siteKey m M D T hT
  Flat.elements _

def smallSiteKey (G : Site n H m) : Flat (Origin.SmallRaw n G.d M (G.Header D M)) := by
  rw [← siteHeader_eq m M D T hT G]
  let f := Raw.rootDepth (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
  exact Flat.small n G.d M (Anchor.localBits (Upper.D M G.d.val)) f
    (Raw.rootCell (T G.h.val G.lo.val) f)

def smallSiteList : List (SmallSites m M D) :=
  letI := smallSiteFintype m M D T hT
  letI := smallSiteKey m M D T hT
  Flat.elements _

end IntervalSums.Signed.Gram.Incidence
