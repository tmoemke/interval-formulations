/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramProgram
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common polynomial bound for assembling a Gram program

The state bounds for the coordinate automata may have any fixed degree
`u`. The grammar bound here allows degree 104 for both the tuple and
node alphabets. The operation count includes the linear table scans
in the tree dynamic program and the final dense coefficient matrix.
-/

namespace IntervalSums.Signed.Gram.Grammar

open Enumerate Flow Flow.TreeGram

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

variable {B u n H K : ℕ} {S A I Z C : Type}

theorem matrix_within [Fintype A] [Fintype Z] [Fintype C]
    (hB : 27 ≤ B) (hn : n ≤ B) (hH : H ≤ B)
    (hA : Fintype.card A ≤ B) (hZ : Fintype.card Z ≤ B)
    (hC : Fintype.card C ≤ B) (hK : K ≤ B) :
    Within B (Fintype.card (Index C A Z n H K)) 18 ∧
    Within B (Fintype.card (Output (Columns C n H K) (axes n A Z))) 56 := by
  have hb : 2 ≤ B := by omega
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₂ := Within.one hb
  have hc : Within B (Fintype.card (Columns C n H K)) 11 := by
    rw [column_count]
    exact Within.raise hb (Within.add hb (Within.one hC)
      (((Within.one hn).add hb h₁).mul
        (((Within.one hH).add hb h₂).mul (h₂.mul (Within.one hK))))) (by decide)
  have ha : Within B (Fintype.card (axes n A Z)) 4 := by
    simp only [axes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Within.add hb ((Within.one hn).mul (Within.one hA)) (Within.one hZ)
  have hi : Within B (Fintype.card (Index C A Z n H K)) 18 := by
    simpa only [Index,Fields,Fintype.card_option,Fintype.card_sum] using
      (hc.add hb ha).add hb h₁
  refine ⟨hi,?_⟩
  simpa only [Output,Fields,Fintype.card_option,Fintype.card_sum,Aux,Index] using
    ((hc.add hb (hi.add hb hi)).add hb ha).add hb h₁

theorem cost_within {t r : ℕ} (hB : 27 ≤ B)
    (hn : Within B n 104) (ht : Within B t 104) (hr : Within B r u) :
    Within B (TreeGram.cost n n t (r^2)) (750 + 16*u) := by
  have hb : 2 ≤ B := by omega
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₂ := Within.one hb
  have h₃ := Within.one (show 3 ≤ B by omega)
  have h₄ := Within.one (show 4 ≤ B by omega)
  have hk := hr.pow 2
  have hu : Within B (unaryCost n (r^2)) (u*2 + (1 + (1 + (104 + u*2)) + 1)) :=
    hk.mul (h₃.add hb (h₂.mul (hn.mul hk)))
  have hs := hk.mul ((hk.mul (h₄.add hb (h₄.mul (hn.mul hk)))).add hb h₁)
  have ha := (h₁.add hb hu).add hb hs
  have hd := (hn.mul hk).mul ((ht.mul (ha.add hb h₂)).add hb h₁)
  exact Within.raise hb ((hn.mul hd).add hb (hn.mul (hu.add hb h₂))) (by omega)

theorem assembly_within {N t r i f : ℕ} (hB : 27 ≤ B)
    (hN : Within B N 104) (ht : Within B t 104) (hr : Within B r (u+1))
    (hi : Within B i 18) (hf : Within B f 56) :
    Within B (i^2 * (TreeGram.cost N N t (r^2)+1) + f^2 * (2*i^2+3))
      (1000+16*u) := by
  have hb : 2 ≤ B := by omega
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₂ := Within.one hb
  have h₃ := Within.one (show 3 ≤ B by omega)
  have hp := cost_within hB hN ht hr
  have ha := (hi.pow 2).mul (hp.add hb h₁)
  have hc := (hf.pow 2).mul ((h₂.mul (hi.pow 2)).add hb h₃)
  exact Within.raise hb (ha.add hb hc) (by omega)

variable {k : ℕ} [Fintype I] [DecidableEq A]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    (M : C → Test (TurnRead.Choice P V k)) (Y : Z → Test (TurnRead.Choice P V k))
    [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (TurnRead.Choice P V k)]
    [Fintype (Nodes n V.H (Scale.digits ε) k S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) k S)]
    [DecidablePred (TurnRead.base P V k).root]

theorem program_within (hB : 27 ≤ B) (hn : n ≤ B) (hH : V.H ≤ B)
    (hA : Fintype.card A ≤ B) (hZ : Fintype.card Z ≤ B)
    (hC : Fintype.card C ≤ B) (hK : K ≤ B)
    (hN : Within B (Fintype.card (Nodes n V.H (Scale.digits ε) k S)) 104)
    (hT : Within B (Fintype.card (TurnRead.Choice P V k)) 104)
    (hm : ∀ c, Within B (Fintype.card (M c).State) u)
    (hy : ∀ z, Within B (Fintype.card (Y z).State) u) :
    Within B (program M Y K).ops (1000 + 16*u) := by
  have hb : 2 ≤ B := by omega
  have hr : 2 ≤ B^(u+1) := Within.raise hb (Within.one hb) (by omega)
  obtain ⟨hi,hf⟩ := matrix_within hB hn hH hA hZ hC hK
  exact (program_ops M Y K hr (fun c => Within.raise hb (hm c) (Nat.le_succ u))
    (fun z => Within.raise hb (hy z) (Nat.le_succ u))).trans
      (assembly_within hB hN hT (show Within B (B^(u+1)) (u+1) from le_rfl) hi hf)

end IntervalSums.Signed.Gram.Grammar
