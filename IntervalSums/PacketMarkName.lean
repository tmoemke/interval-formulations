/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTruth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single leaf name in a restricted transcript

The leaf, including its absolute physical header, is preserved on
each edge carrying its pivot. It is independent of the comparison
seed on truthful scans.
-/
namespace IntervalSums.Upper.NamedKey
open Classical Finset GridFit Anchor.Subdivision.Witness Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m M : ℕ} {Ω Ω' : Type} {k : Fin (Full.cap m)}
  (A : Origin M Ω k) (B : Origin M Ω' k) (s t : Origin.Scope k)

namespace GridFit.Origin

abbrev MarkName (M : ℕ) (k : Fin (Full.cap m)) :=
  Σ H : PhysicalHeader, Name (m-k.val/2) (D M k.val) H.f

def nameAt (v : A.Trace s) (i : Fin (perfect (m-k.val/2)).size) : MarkName M k :=
  ⟨A.H,(profile _ _ _ _ _).name (admitPaths _ _ _ _ _) s.K v.1 i⟩

theorem scan_name (p : Policy) (ω : Ω)
    {i : Fin (perfect (m-k.val/2)).size} (hi : i ∈ s.K) :
    A.nameAt s (A.scan p s ω) i = ⟨A.H,(A.W ω).leaf (A.hz ω) i⟩ :=
  congrArg (Sigma.mk A.H) ((A.W ω).retained_eq (A.hz ω) ((perfect _).subset_kept _ hi))

end GridFit.Origin

namespace PatternRoles.Point

theorem read_name (ht : Point.smaller rfl s t)
    {v : A.Trace s} {w : B.Trace t}
    (hr : Point.read A B rfl s t ht v = some w) (hh : A.H = B.H)
    {i : Fin (perfect (m-k.val/2)).size} (hi : i ∈ t.K) :
    A.nameAt s v i = B.nameAt t w i := by
  change (A.narrow s t ht v).bind convert = some w at hr
  rcases A with ⟨H,z,g,W,hz,b⟩
  rcases B with ⟨H',z',g',W',hz',b'⟩
  change H = H' at hh
  subst H'
  unfold Origin.narrow at hr
  split at hr
  · rename_i h
    rw [Option.bind_some,convert_eq (HEq.refl h.choose)] at hr
    have hc := h.choose_spec
    cases hr
    have he := (profile (m-k.val/2) (D M k.val) H.d H.f H.c).name_forget
      (admitPaths _ _ _ _ _) ht v.1 i ((perfect _).subset_kept _ hi)
    rw [hc.1] at he
    exact congrArg (Sigma.mk H) he
  contradiction

end PatternRoles.Point
end
end IntervalSums.Upper.NamedKey
