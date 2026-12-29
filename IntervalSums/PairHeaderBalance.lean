/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairAlphabet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared edge balance after summing over short headers

Both sides select their own header class on each word and shift.
The classes need not coincide. The same test can see the full ordered
list, the two decoded physical headers and both restricted transcripts.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical Finset Flow Flow.System Origin Draw
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r d t l : ℕ} {Ω J X I C I' C' : Type} {k k' : Fin (Full.cap m)}
  [Fintype J] (A : J → Origin P Ω k) (B : J → Origin P Ω k') (p p' : Policy)
  (s : Scope k) (s' : Scope k') (hl : l ≤ d)
  (ha : d ≤ m-k.val/2) (hb : d ≤ m-k'.val/2)
  (gate : Ω → Prop) (header : J → Fin 4 → Context n m P r)
  (cut cut' : X → ℝ)
  (u : (I ⊕ C) ≃ Fin (slots (2^d) t l))
  [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [∀ b, Nonempty (I ↪ Child (2^d) t l b)]

section Sum

variable {D : Type} (ht : t ≤ d) (pick : Ω → J) (μ : Law Bool) (v : Bool → Law X)
    (store : ∀ i, Data (A i) (B i) s s' → Store D X I C (2^d) t l) (port : Port)

def across (ω : Ω) (f : D → ℝ) :=
  ∑ i, (observe (A i) (B i) p p' s s' ht hl ha hb
    (fun x => gate x ∧ i = pick x) (header i) cut cut' u μ v (store i) port).test ω f

theorem across_eq (hμ : μ.Normal) (hv : ∀ j, (v j).Normal) (ω : Ω) (f : D → ℝ) :
    across A B p p' s s' hl ha hb gate header cut cut' u ht pick μ v store port ω f =
    if gate ω then
      ((store (pick ω) (selected (A (pick ω)) (B (pick ω)) p p' s s' ω)).report μ v
        (label (A (pick ω)) (B (pick ω)) p p' hl ha hb cut cut' ω) port).avg f
    else 0 := by
  rw [across,sum_eq_single_of_mem (pick ω) (mem_univ _)]
  · rw [observe_test (hμ := hμ) (hv := hv)]
    simp
  intro i _ hi
  rw [observe_test (hμ := hμ) (hv := hv),if_neg (fun h => hi h.2)]

end Sum

variable (a : Scope k) (a' : Scope k') (header' : J → Fin 4 → Context n m P r)
    (u' : (I' ⊕ C') ≃ Fin (slots (2^d) (t+1) l))
    {L S Y Z : Type} {problem : Instance n L S Y Z} (R : PairAddress problem X)
    [Fintype Z] [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
    [∀ b, Nonempty (I' ↪ Child (2^d) (t+1) l b)]

theorem across_balanced (ht : t+1 ≤ d) (h : a.K ⊆ s.K) (h' : a'.K ⊆ s'.K)
    (j : Bool) (lo mid hi mid' : ℕ) (hlow : lo ≤ mid) (hhigh : mid ≤ hi)
    (h₁ : (if j then mid else lo) ≤ mid') (h₂ : mid' ≤ (if j then hi else mid))
    (pick pick' : Ω → J) (ω : Ω)
    (hA : gate ω → (A (pick ω)).point ω = (A (pick' ω)).point ω)
    (hB : gate ω → (B (pick ω)).point ω = (B (pick' ω)).point ω)
    (f : Wire (Message A B a a') X (m+1) (2^d) l → ℝ) :
    let hcap := ht.trans (ha.trans (Nat.sub_le _ _))
    let l₀ := if j then mid else lo
    let l₁ := if j then hi else mid
    let out := fun i z => Wire.store (X := X) (upper A B a a' h h' j i z)
      (hcap.trans (Nat.le_succ _)) u
    let recv := fun i z => Wire.store (X := X) (lower A B a a' i z) (Nat.succ_le_succ hcap) u'
    across A B p p' s s' hl ha hb gate header cut cut' u (Nat.le_of_succ_le ht) pick
      (R.μ lo mid hi) (R.v lo mid hi) out (Wire.side j) ω f =
    across A B p p' a a' hl ha hb gate header' cut cut' u' ht pick'
      (R.μ l₀ mid' l₁) (R.v l₀ mid' l₁) recv .source ω f := by
  dsimp only
  rw [across_eq (hμ := R.μ_normal _ _ _ hlow hhigh) (hv := R.v_normal lo mid hi),
    across_eq (hμ := R.μ_normal _ _ _ h₁ h₂) (hv := R.v_normal _ mid' _)]
  by_cases hg : gate ω
  · rw [if_pos hg,if_pos hg,Wire.outgoing,Wire.incoming _ _ _ _ _ _ (Nat.succ_ne_zero _)
      (R.μ_normal _ _ _ h₁ h₂) (R.v_normal _ _ _),read_eq A B p p' a a' h h' j (hA hg) (hB hg),
      label_point p p' hl ha hb (hA hg) (hB hg) cut cut']
    have hv : R.v lo mid hi j = R.law (if j then mid else lo) (if j then hi else mid) := by
      cases j <;> rfl
    simp only [Wire.listLaw,Law.map_avg,hv]
    exact (R.bind_iid _ _ _ h₁ h₂ _ _).symm
  rw [if_neg hg,if_neg hg]

end
end IntervalSums.Upper.NamedKey.GridFit.Target
