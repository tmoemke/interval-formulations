/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalLayer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable product of all verification and grid layers
-/
namespace IntervalSums.Signed.Gram
open Finset Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Comparison.Pivot.Band Anchor.Subdivision Upper Upper.NamedKey Upper.NamedKey.GridFit

abbrev FramePlan (n m M e : ℕ) := PhysicalSeeds m M → Fin e → LayerPlan n m M

namespace FramePlan

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M m e : ℕ}
    (p : FramePlan n m M e)

abbrev Column := ∀ b, Σ s, (p s b).Column

def read : p.Column → Test (Decor P X δ H E (TurnRead.rules k)) :=
  jointTest (fun b z => (p z.1 b).read z.2)

local notation "run" => p.read (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)

theorem read_bits (u : p.Column) : Bits ((run) u).read :=
  joint_bits _ (fun b z => (p z.1 b).read_bits z.2) u

theorem read_states (u : p.Column) : ((run) u).states ≤ 2 ^ (e * layerBits m) := by
  have hh := joint_states (T := Decor P X δ H E (TurnRead.rules k))
    (L := fun b : Fin e => Σ s, (p s b).Column)
    (fun b z => (p z.1 b).read z.2) (fun _ => layerBits m)
    (fun b z => (p z.1 b).read_states z.2) u
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact hh

variable {Ω : Type} (x : Ω → Flow.Tree (Decor P X δ H E (TurnRead.rules k))) (g : Ω → Prop)

theorem offered (A : PhysicalSeeds m M → Fin e → Bundle m M Ω)
    (h : ∀ s b i, (p s b).Handles x g ((A s b).2 i))
    (u : ∀ b, Σ s, (A s b).Rows) :
    Offered x g p.read (fun ω => ∏ b, (A (u b).1 b).value (u b).2 ω) := by
  refine offered_joint x g _ (fun b ω => (A (u b).1 b).value (u b).2 ω) ?_
  intro b
  obtain ⟨q,c,hc,he⟩ :=
    (p (u b).1 b).bundle x g _ (h _ _) (u b).2
  exact ⟨⟨(u b).1,q⟩,c,hc,he⟩

end FramePlan
end IntervalSums.Signed.Gram
