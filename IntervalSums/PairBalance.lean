/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairObservable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unconditional local balance on physical record tests

Both ends independently select the verification context. On the upper
side the state uses only the restriction of the selected transcript.
On the lower side no data from the earlier target root are used.
The equality tests the whole state, including the two labels of every
address and the restricted verification observation.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical Flow Flow.System Origin Draw
noncomputable section

set_option synthInstance.maxSize 2048

variable {m P n r d t l : ℕ} {Ω X I C I' C' : Type} {k k' : Fin (Full.cap m)}
  (A : Origin P Ω k) (B : Origin P Ω k') (p p' : Policy)
  (s a : Scope k) (s' a' : Scope k') (hl : l ≤ d)
  (ha : d ≤ m-k.val/2) (hb : d ≤ m-k'.val/2)
  (gate gate' : Ω → Prop) (header header' : Fin 4 → Context n m P r)
  (cut cut' : X → ℝ)
  (u : (I ⊕ C) ≃ Fin (slots (2^d) t l))
  (u' : (I' ⊕ C') ≃ Fin (slots (2^d) (t+1) l))
  {L S J Z : Type} {problem : Instance n L S J Z} (R : PairAddress problem X)
  [Fintype X] [Fintype Z] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']


variable [∀ b, Nonempty (I ↪ Child (2^d) t l b)]
    [∀ b, Nonempty (I' ↪ Child (2^d) (t+1) l b)]

/-- A common edge event can have zero mass. The two sides can use
different catalogue headers, split points and copy lengths. -/
theorem balanced (ht : t+1 ≤ d) (h : a.K ⊆ s.K) (h' : a'.K ⊆ s'.K)
    (j : Bool) (lo mid hi mid' : ℕ) (hlow : lo ≤ mid) (hhigh : mid ≤ hi)
    (h₁ : (if j then mid else lo) ≤ mid') (h₂ : mid' ≤ (if j then hi else mid))
    (ω : Ω) (f : Wire (Option (Data A B a a')) X (m+1) (2^d) l → ℝ) :
    let hcap := ht.trans (ha.trans (Nat.sub_le _ _))
    let l₀ := if j then mid else lo
    let l₁ := if j then hi else mid
    let upper := fun z => Wire.store (X := X) (up A B a a' j (transfer A B s a s' a' h h' z))
      (hcap.trans (Nat.le_succ _)) u
    let lower := fun z => Wire.store (X := X) (down A B a a' z) (Nat.succ_le_succ hcap) u'
    (observe A B p p' s s' (Nat.le_of_succ_le ht) hl ha hb gate header cut cut' u
      (R.μ lo mid hi) (R.v lo mid hi) upper (Wire.side j)).test ω f =
    (observe A B p p' a a' ht hl ha hb gate header' cut cut' u'
      (R.μ l₀ mid' l₁) (R.v l₀ mid' l₁) lower .source).test ω f := by
  dsimp only
  rw [observe_test (hμ := R.μ_normal _ _ _ hlow hhigh) (hv := R.v_normal lo mid hi),
    observe_test (hμ := R.μ_normal _ _ _ h₁ h₂) (hv := R.v_normal _ mid' _)]
  by_cases hg : gate ω
  · rw [if_pos hg,if_pos hg]
    have he := shared A B p p' s a s' a' hl ha hb gate gate header header'
      cut cut' u u' R ht h h' j lo mid hi mid' h₁ h₂ ω
      (selected A B p p' s s' ω) (selected A B p p' a a' ω)
      (by rw [batch_mass,if_pos ⟨hg,rfl⟩]; exact one_ne_zero)
      (by rw [batch_mass,if_pos ⟨hg,rfl⟩]; exact one_ne_zero) f
    dsimp only at he
    rw [batch_code,batch_code] at he
    exact he
  rw [if_neg hg,if_neg hg]

end
end IntervalSums.Upper.NamedKey.GridFit.Target
