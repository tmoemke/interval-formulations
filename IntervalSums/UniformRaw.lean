/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSiteRecords
public import IntervalSums.PacketSignedColumns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recording raw physical answers by cut index

Even at high refinement, each truthful pivot is one of n+2 physical
coordinates. Its leaf and the cut index reproduce the full raw number.
The remaining sparse transcript is retained unchanged.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Anchor.Subdivision Anchor.Subdivision.Witness Comparison.Pivot.Band
  Labels.Multi
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m M n : ℕ} {d : Fin (IntervalSums.Full.cap m)} {H : PhysicalHeader}

abbrev Letters (d : Fin (IntervalSums.Full.cap m)) (M : ℕ) (H : PhysicalHeader) :=
  LeafName (perfect (m-d.val/2)).size (D M d.val) H.f

abbrev Transcript (d : Fin (IntervalSums.Full.cap m)) (M : ℕ) (H : PhysicalHeader) :=
  Indexed.Index (perfect (m-d.val/2)) (2^(m-d.val/2)) 0 (U M d.val)
    ((header (m-d.val/2) (D M d.val) H.d H.f H.c).Data (m-d.val/2)
      (x := perfect (m-d.val/2)))

abbrev SmallRaw (n : ℕ) (d : Fin (IntervalSums.Full.cap m)) (M : ℕ) (H : PhysicalHeader) :=
  Panel (Fin (perfect (m-d.val/2)).size) (Letters d M H × Fin (n+2)) 2 × Transcript d M H

def restoreLetter (T : ℕ → ℝ) (p : Letters d M H × Fin (n+2)) :
    Letters d M H × Comparison.Number H.d :=
  (p.1,Anchor.Subdivision.raw (follow H.c p.1.path) (p.1.bits H.d) H.d (T p.2.val))

def restoreRaw (T : ℕ → ℝ) (u : SmallRaw n d M H) : RawColumns d M H :=
  (u.1.map (fun v => ⟨v.1,fun i => restoreLetter (n := n) T (v.2 i)⟩),u.2)


variable {Ω : Type} (A : Origin M Ω d) (ω : Ω)

theorem restore_raw_nonzero (T : ℕ → ℝ)
    (ht : ∀ i, ∃ t : Fin (n+2), T t.val = A.z ω i)
    (e : RawColumns d M A.H) (he : A.rawRecord ω e ≠ 0) :
    ∃ c : SmallRaw n d M A.H, restoreRaw T c = e := by
  choose t ht using ht
  rcases e with ⟨_|⟨K,f⟩,s⟩
  · simp [rawRecord,jointEntry,Panel.truth] at he
  have hh : f = fun i => (A.W ω).rawAnswer (A.hz ω) i.val := by
    by_contra hf
    apply he
    simp only [rawRecord,jointEntry,Panel.truth,if_neg hf,zero_mul]
  subst f
  refine ⟨(some ⟨K,fun i => ((A.W ω).leaf (A.hz ω) i.val,
    t ((perfect (m-d.val/2)).orderAt 0 i.val))⟩,s),?_⟩
  simp only [restoreRaw,Option.map_some,restoreLetter,rawAnswer,value,ht]

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
