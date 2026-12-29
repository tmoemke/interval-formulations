/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalNonneg
public import IntervalSums.UniformFamilyKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage of the compressed endpoint table by padded readers

The script tests and physical gate are taken together, so no sum over
uncompressed keys is required.
-/
namespace IntervalSums.Signed.Gram
open Classical Finset Flow.TreeGram.Automaton Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.Uniform

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z Ω : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M m : ℕ}
    [DecidableEq (Decor P X δ H E (TurnRead.rules k))]
    (x : Ω → Flow.Tree (Decor P X δ H E (TurnRead.rules k)))

local notation "Label" => Decor P X δ H E (TurnRead.rules k)
local notation "Key" => Skeleton n m 16
local notation "Probe" => Location m 16 × Bool

theorem offer_compressed (F : GridFit.Family m M 16 Ω Label Key)
    (Q : Label → Key → FramePlan n m M 16)
    (ref : Label → Fin 16 → Source m → ℝ)
    (key : Label → Ω → FullKey n m M 16)
    (A : Label → Key → Comparison.Seed _ (zero_lt_one.trans (scale_gt n m)) →
      (Probe → Script (Upper.Uniform.scale n m) (Upper.Uniform.scale n m)) → Test Label)
    (hk : ∀ v ω, F.code v ω = skeleton (key v ω))
    (hf : ∀ v w s b i, (Q v w s b).Handles x (fun ω => skeleton (key v ω) = w)
      ((F.layer v w s b).2 i))
    (hv : ∀ v ω, (x ω).count v = 0 ∨ (x ω).count v = 1)
    (ha : ∀ v w s e ω, 0 < (x ω).count v →
      ((A v w s e).eval (x ω) : ℝ) = if skeleton (key v ω) = w ∧
        ∀ j, Script.accepts s (e j) (points (ref v) (key v ω) j) then 1 else 0)
    (z : Table F) :
    Offered x (fun _ => True)
      (fun p : Upper.Uniform.Column (zero_lt_one.trans (scale_gt n m)) (Upper.Uniform.scale n m) Probe
          (Σ v : Label, Σ w : Key, (Q v w).Column) =>
        gated p.2.2.1 (A p.2.2.1 p.2.2.2.1 p.1 p.2.1) (Q p.2.2.1 p.2.2.2.1).read p.2.2.2.2)
      (fun ω => key_table F x ref key ω z) := by
  let v := z.2.2.1
  let w := z.2.2.2.1
  let u := z.2.2.2.2
  let g (ω : Ω) := skeleton (key v ω) = w ∧
    ∀ j, Script.accepts z.1 (z.2.1 j) (points (ref v) (key v ω) j)
  have hh := (Q v w).offered x (fun ω => 0 < (x ω).count v ∧ g ω)
    (F.layer v w) (fun s b i c => by
      obtain ⟨r,y,hy,hr⟩ := hf v w s b i c
      exact ⟨r,y,hy,fun ω hω => hr ω hω.2.1⟩) u
  have he := gated_offer x v (A v w z.1 z.2.1) _ (fun ω => key_table F x ref key ω z)
    _ g (hv v) (ha v w z.1 z.2.1) hh (fun ω => by
      dsimp only [key_table,GridFit.Family.table,Uniform.records,GridFit.Family.records,
        GridFit.Family.On,g,u,v,w]
      simp only [hk]
      split
      · rename_i h
        split
        · next h' => rw [if_pos ⟨h'.1,h'.2,h⟩]
        next h' => rw [if_neg (fun hi => h' ⟨hi.1,hi.2.1⟩)]
      next h =>
        rw [if_neg (fun hi => h hi.2.2)])
  obtain ⟨r,c,hc,hr⟩ := he
  exact ⟨(z.1,z.2.1,⟨v,w,r⟩),c,hc,hr⟩

end IntervalSums.Signed.Gram
