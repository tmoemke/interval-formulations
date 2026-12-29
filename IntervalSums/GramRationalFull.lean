/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalNonneg
public import IntervalSums.UniformFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage of the original full-key table by padded readers

A single proposed header suffices. Distinct layer headers force a zero
row. When they agree, each layer carries its own seed and the omitted
panel contributes a nonnegative scalar.
-/
namespace IntervalSums.Signed.Gram
open Classical Finset Flow.TreeGram.Automaton Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z Ω : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M m : ℕ}
    [DecidableEq (Decor P X δ H E (TurnRead.rules k))]
    (x : Ω → Flow.Tree (Decor P X δ H E (TurnRead.rules k)))

local notation "Label" => Decor P X δ H E (TurnRead.rules k)
local notation "Header" => Headers n m M (ExpandedPositions.width 16 m)

theorem offer_full (d : CatalogueData n m M (ExpandedPositions.width 16 m) 16 Ω Label)
    (Q : Label → Header → FramePlan n m M 16) (A : Label → Header → Test Label)
    (hb : ∀ v w b, d.raw v w b = .blank)
    (hf : ∀ v w s b, (Q v w s b).Covers x (fun ω => w = d.choose ω v)
      ((d.frame v (w,s)).atLayer b))
    (hv : ∀ v ω, (x ω).count v = 0 ∨ (x ω).count v = 1)
    (ha : ∀ v w ω, 0 < (x ω).count v →
      ((A v w).eval (x ω) : ℝ) = if w = d.choose ω v then 1 else 0)
    (z : (d.layout x).Column) :
    Offered x (fun _ => True)
      (fun p : Σ v : Label, Σ w : Header, (Q v w).Column =>
        gated p.1 (A p.1 p.2.1) (Q p.1 p.2.1).read p.2.2)
      (fun ω => (d.layout x).records ω z) := by
  let v := z.1
  let w := (z.2 0).1.1
  let s (b : Fin 16) := (z.2 b).1.2
  obtain ⟨t,ht,he⟩ := d.omit_panel x hb z
  by_cases hw : ∀ b, (z.2 b).1.1 = w
  · have hm (b : Fin 16) : ∃ q : (d.bundle v (w,s b) b).Rows,
        ∀ ω, (d.bundle v (z.2 b).1 b).value (z.2 b).2.2 ω =
          (d.bundle v (w,s b) b).value q ω :=
      Bundle.move (by rw [show (z.2 b).1 = (w,s b) from Prod.ext (hw b) rfl]) _
    choose q hq using hm
    let a := fun s b => d.bundle v (w,s) b
    have hh := (Q v w).offered x (fun ω => 0 < (x ω).count v ∧ w = d.choose ω v)
      a (fun s b i c => by
        obtain ⟨r,y,hy,hr⟩ := hf v w s b i c
        exact ⟨r,y,hy,fun ω hω => hr ω hω.2⟩)
      (fun b => ⟨s b,q b⟩)
    have ht' := gated_offer x v (A v w) _ (d.physical x z)
      _ (fun ω => w = d.choose ω v) (hv v) (ha v w) hh (fun ω => by
        unfold CatalogueData.physical
        split
        · next h =>
          apply prod_congr rfl
          intro b _
          rw [if_pos (show d.gate x v (z.2 b).1 ω from ⟨h.1,(hw b).trans h.2⟩)]
          exact hq b ω
        next h =>
          exact prod_eq_zero (mem_univ 0) (if_neg h))
    obtain ⟨r,y,hy,hr⟩ := ht'
    exact ⟨⟨v,w,r⟩,t*y,mul_nonneg ht hy,fun ω hω => by dsimp only; rw [he,hr ω hω,mul_assoc]⟩
  obtain ⟨b,hb⟩ := not_forall.mp hw
  refine ⟨⟨v,w,fun i => ⟨s i,fun _ => none⟩⟩,0,le_rfl,fun ω _ => ?_⟩
  have hh : d.physical x z ω = 0 := by
    by_cases h : d.gate x v (z.2 0).1 ω
    · exact prod_eq_zero (mem_univ b) (if_neg (fun hi => hb (hi.2.trans h.2.symm)))
    exact prod_eq_zero (mem_univ 0) (if_neg h)
  dsimp only
  rw [he,hh,mul_zero,zero_mul]

end IntervalSums.Signed.Gram
