/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairOverlap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The same joint state at both ends of a shared edge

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

def up (j : Bool) (x : Option (Data A B a a')) (i : Port) :=
  if i = Wire.side j then x else none

def down (x : Data A B a a') (i : Port) :=
  if i = .source then some x else none

theorem shared (ht : t+1 ≤ d) (h : a.K ⊆ s.K) (h' : a'.K ⊆ s'.K)
    (j : Bool) (lo mid hi mid' : ℕ)
    (h₁ : (if j then mid else lo) ≤ mid') (h₂ : mid' ≤ (if j then hi else mid))
    (ω : Ω) (z : Data A B s s') (z' : Data A B a a')
    (hz : (batch A B p p' s s' (Nat.le_of_succ_le ht) hl ha hb gate header cut cut' u z).view.mass ω ≠ 0)
    (hz' : (batch A B p p' a a' ht hl ha hb gate' header' cut cut' u' z').view.mass ω ≠ 0)
    (f : Wire (Option (Data A B a a')) X (m+1) (2^d) l → ℝ) :
    let hcap := ht.trans (ha.trans (Nat.sub_le _ _))
    let source := batch A B p p' s s' (Nat.le_of_succ_le ht) hl ha hb gate header cut cut' u z
    let child := batch A B p p' a a' ht hl ha hb gate' header' cut cut' u' z'
    let l₀ := if j then mid else lo
    let l₁ := if j then hi else mid
    let upper := Wire.store (X := X) (up A B a a' j (transfer A B s a s' a' h h' z))
      (hcap.trans (Nat.le_succ _)) u
    let lower := Wire.store (X := X) (down A B a a' z') (Nat.succ_le_succ hcap) u'
    (upper.report (R.μ lo mid hi) (R.v lo mid hi) (source.code ω) (Wire.side j)).avg f =
      (lower.report (R.μ l₀ mid' l₁) (R.v l₀ mid' l₁) (child.code ω) .source).avg f := by
  have hcap := ht.trans (ha.trans (Nat.sub_le _ _))
  rw [batch_mass] at hz hz'
  have he : gate ω ∧ z = selected A B p p' s s' ω := by
    by_contra hn
    exact hz (if_neg hn)
  have he' : gate' ω ∧ z' = selected A B p p' a a' ω := by
    by_contra hn
    exact hz' (if_neg hn)
  have heq : transfer A B s a s' a' h h' z = some z' := by
    rw [he.2,he'.2,transfer_selected]
  dsimp only
  rw [Wire.outgoing,Wire.incoming _ _ _ _ _ _ (Nat.succ_ne_zero _)
    (R.μ_normal _ _ _ h₁ h₂) (R.v_normal _ _ _),batch_code,batch_code,heq]
  simp only [up,down,Wire.listLaw,Law.map_avg]
  have hv : R.v lo mid hi j = R.law (if j then mid else lo) (if j then hi else mid) := by
    cases j <;> rfl
  rw [hv]
  exact (R.bind_iid _ _ _ h₁ h₂ (label A B p p' hl ha hb cut cut' ω)
    (fun y => f (Wire.send (some z') (hcap.trans (Nat.le_succ _)) y))).symm

end
end IntervalSums.Upper.NamedKey.GridFit.Target
