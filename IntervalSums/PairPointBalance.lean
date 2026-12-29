/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairBalance
public import IntervalSums.SourcePoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared edge laws from agreement at the tested word

The two tuples may choose different representatives to complete their
physical sources away from the edge event. The lower transcript is read
in the fixed alphabet of the upper tuple. On the event, the two point
equalities identify both the transcript and every labelled address.
Outside it both tests vanish, even if the alphabets differ.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical Flow Flow.System Origin Draw
noncomputable section

set_option synthInstance.maxSize 4096

variable {m P n r d t l : ℕ} {Ω Ω' X I C I' C' : Type} {k k' : Fin (Full.cap m)}
  (A : Origin P Ω k) (B : Origin P Ω k') (p p' : Policy)
  (s a : Scope k) (s' a' : Scope k') (hl : l ≤ d)
  (ha : d ≤ m-k.val/2) (hb : d ≤ m-k'.val/2)

/-- A fixed map of records, independent of the tested word. A mismatched
transcript type yields no record. -/
def downAs {Y : Type} (z : Y) : Port → Option (Data A B a a') :=
  if h : Y = Data A B a a' then down A B a a' (cast h z) else fun _ => none

theorem downAs_eq {Y : Type} {z : Data A B a a'} {y : Y} (he : HEq z y) :
    downAs A B a a' y = down A B a a' z := by
  cases he
  rw [downAs,dif_pos rfl]
  rfl

private theorem pair_heq {U U' V V' : Type} {u : U} {u' : U'} {v : V} {v' : V'}
    (hu : HEq u u') (hv : HEq v v') : HEq (u,v) (u',v') := by
  cases hu
  cases hv
  rfl

section Point
variable {A B} {A' : Origin P Ω' k} {B' : Origin P Ω' k'} {ω : Ω} {ω' : Ω'}
    (hA : A.point ω = A'.point ω') (hB : B.point ω = B'.point ω')

include hA hB in
theorem downAs_selected :
    downAs A B a a' (selected A' B' p p' a a' ω') =
      down A B a a' (selected A B p p' a a' ω) :=
  downAs_eq A B a a' (pair_heq (Origin.scan_eq hA p a) (Origin.scan_eq hB p' a'))

include hA hB in
theorem label_point (cut cut' : X → ℝ) :
    label A B p p' hl ha hb cut cut' ω = label A' B' p p' hl ha hb cut cut' ω' := by
  unfold label
  rw [Origin.vector_eq hA p,Origin.vector_eq hB p']

end Point

variable (A' : Origin P Ω k) (B' : Origin P Ω k')
  (gate gate' : Ω → Prop) (header header' : Fin 4 → Context n m P r)
  (cut cut' : X → ℝ)
  (u : (I ⊕ C) ≃ Fin (slots (2^d) t l))
  (u' : (I' ⊕ C') ≃ Fin (slots (2^d) (t+1) l))
  {L S J Z : Type} {problem : Instance n L S J Z} (R : PairAddress problem X)
  [Fintype X] [Fintype Z] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
  [∀ b, Nonempty (I ↪ Child (2^d) t l b)]
  [∀ b, Nonempty (I' ↪ Child (2^d) (t+1) l b)]

/-- The gate predicates and both pairs of physical sources need agree only
at the word being tested. No equality of sources is needed on a null event. -/
theorem balanced_point (ht : t+1 ≤ d) (h : a.K ⊆ s.K) (h' : a'.K ⊆ s'.K)
    (j : Bool) (lo mid hi mid' : ℕ) (hlow : lo ≤ mid) (hhigh : mid ≤ hi)
    (h₁ : (if j then mid else lo) ≤ mid') (h₂ : mid' ≤ (if j then hi else mid))
    (ω : Ω) (hg : gate ω ↔ gate' ω)
    (hA : gate ω → A.point ω = A'.point ω) (hB : gate ω → B.point ω = B'.point ω)
    (f : Wire (Option (Data A B a a')) X (m+1) (2^d) l → ℝ) :
    let hcap := ht.trans (ha.trans (Nat.sub_le _ _))
    let l₀ := if j then mid else lo
    let l₁ := if j then hi else mid
    let upper := fun z => Wire.store (X := X) (up A B a a' j (transfer A B s a s' a' h h' z))
      (hcap.trans (Nat.le_succ _)) u
    let lower := fun z : Data A' B' a a' =>
      Wire.store (X := X) (downAs A B a a' z) (Nat.succ_le_succ hcap) u'
    (observe A B p p' s s' (Nat.le_of_succ_le ht) hl ha hb gate header cut cut' u
      (R.μ lo mid hi) (R.v lo mid hi) upper (Wire.side j)).test ω f =
    (observe A' B' p p' a a' ht hl ha hb gate' header' cut cut' u'
      (R.μ l₀ mid' l₁) (R.v l₀ mid' l₁) lower .source).test ω f := by
  refine (balanced A B p p' s a s' a' hl ha hb gate header header' cut cut' u u' R
    ht h h' j lo mid hi mid' hlow hhigh h₁ h₂ ω f).trans ?_
  rw [observe_test (hμ := R.μ_normal _ _ _ h₁ h₂) (hv := R.v_normal _ mid' _),
      observe_test (hμ := R.μ_normal _ _ _ h₁ h₂) (hv := R.v_normal _ mid' _)]
  by_cases hω : gate ω
  · rw [if_pos hω,if_pos (hg.mp hω),downAs_selected p p' a a' (hA hω) (hB hω),
      label_point p p' hl ha hb (hA hω) (hB hω) cut cut']
  rw [if_neg hω,if_neg (mt hg.mpr hω)]

end
end IntervalSums.Upper.NamedKey.GridFit.Target
