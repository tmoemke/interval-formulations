/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JoinedVerification

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying one real coordinate in a sparse physical trace

Retaining the name verifies membership of the real coordinate in its
leaf. Retaining the stable entries verifies every occupied comparison
slot at that pivot. Both checks can be pulled back along a successful
read with the same physical header and seed.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Adaptive Comparison.Batch Flow.Transcript
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {z : ℕ → ℝ} {a D d f U s b s' b' : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    {I : Type} [Fintype I] (α r : I → ℝ) (t : Seed U hU)
    (F : Scale (perfect a) (perfect a).size a b s)
    {K J : Finset (Fin (perfect a).size)} (hk : K.card ≤ s)

def EdgeTrace.checked (v : EdgeTrace a D d f U s b c K) (i : Fin (perfect a).size) (x : ℝ) :=
  let u := (profile a D d f c).name (admitPaths a D d f c) K v.1 i
  (follow c u.path).Contains x ∧
  ∀ j l p y, v.2.val ((i,j),l) = some (p,y) → y = truthful t (u.readRaw c d x) p

theorem trace_checked {i : Fin (perfect a).size} (hi : i ∈ (perfect a).kept K) :
    EdgeTrace.checked t (W.edgeTrace hz α r t F hk) i (z ((perfect a).orderAt 0 i)) := by
  refine ⟨W.retained_contains hz hi,?_⟩
  intro j l p y hy
  rw [W.trace_stable hz α r t F hk] at hy
  simp only [Stable.restrict,Stable.mask,if_pos hi] at hy
  change y = truthful t ((W.retained hz K i).readRaw c d (z ((perfect a).orderAt 0 i))) p
  rw [W.read_raw hz hi]
  have H := (W.checks_iff hz α r t _).mp ((W.reply_iff hz α r t _).mp rfl)
  unfold sourceEntry Stable.extend at hy
  split at hy
  · rename_i h
    exact H.2 ((i,⟨j,h⟩),l) p y hy
  contradiction

theorem EdgeTrace.Child.checked {sub : K ⊆ J} {v : EdgeTrace a D d f U s' b' c J}
    {w : EdgeTrace a D d f U s b c K} (h : Child sub v w)
    {i : Fin (perfect a).size} {x : ℝ} (hi : i ∈ (perfect a).kept K)
    (hw : EdgeTrace.checked t w i x) : EdgeTrace.checked t v i x := by
  have he := (profile a D d f c).name_forget (admitPaths a D d f c) sub v.1 i hi
  rw [h.1] at he
  unfold EdgeTrace.checked
  rw [he]
  refine ⟨hw.1,fun j l p y hy => hw.2 j l p y ?_⟩
  rw [← h.2]
  simp only [Stable.restrict,Stable.mask,if_pos hi,hy]

end
end IntervalSums.Anchor.Subdivision.Witness

namespace IntervalSums.Upper.NamedKey
open Classical Finset GridFit Anchor.Subdivision.Witness Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m P : ℕ} {Ω Ω' : Type} {k : Fin (Full.cap m)}
  (A : Origin P Ω k) (B : Origin P Ω' k) (s t : Origin.Scope k)

namespace GridFit.Origin

def checked (v : A.Trace s) (i : Fin (perfect (m-k.val/2)).size) (x : ℝ) :=
  EdgeTrace.checked A.seed v i x

theorem scan_checked (p : Policy) (ω : Ω)
    {i : Fin (perfect (m-k.val/2)).size} (hi : i ∈ s.K) :
    A.checked s (A.scan p s ω) i (A.z ω ((perfect (m-k.val/2)).orderAt 0 i)) :=
  (A.W ω).trace_checked (A.hz ω) p.α p.u A.seed (perfect_scale _ s.pos) s.room
    ((perfect _).subset_kept _ hi)

end GridFit.Origin

namespace PatternRoles.Point

theorem read_checked (ht : smaller rfl s t) {v : A.Trace s} {w : B.Trace t}
    (hr : read A B rfl s t ht v = some w) (hh : A.H = B.H) (hs : A.seed = B.seed)
    {i : Fin (perfect (m-k.val/2)).size} {x : ℝ} (hi : i ∈ t.K) (hw : B.checked t w i x) :
    A.checked s v i x := by
  change (A.narrow s t ht v).bind convert = some w at hr
  rcases A with ⟨H,z,g,W,hz,b⟩
  rcases B with ⟨H',z',g',W',hz',b'⟩
  change H = H' at hh
  change b = b' at hs
  subst H' b'
  unfold Origin.narrow at hr
  split at hr
  · rename_i h
    rw [Option.bind_some,convert_eq (HEq.refl h.choose)] at hr
    have hc := h.choose_spec
    cases hr
    exact EdgeTrace.Child.checked b hc ((perfect _).subset_kept _ hi) hw
  contradiction

end PatternRoles.Point
end
end IntervalSums.Upper.NamedKey
