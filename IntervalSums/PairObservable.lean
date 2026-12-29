/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairShared

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing out the verification context

Every physical record chosen at a port is a test of the original
catalogue columns. Sum these tests over all transcripts before taking
any signed combination. The gate can be false at some or all words.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Flow Flow.System Origin Draw
noncomputable section

set_option synthInstance.maxSize 2048

variable {m P n r e q d t l : ℕ} {Ω X I C J D : Type} {L : Layout n m P r e Ω J}
    [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

namespace PairInputs
variable [∀ b, Nonempty (I ↪ Child q t l b)] (p : PairInputs L X I C q t l)
  (μ : Law Bool) (v : Bool → Law X) (s : Store D X I C q t l) (i : Port)

def observation : L.Choices D :=
  p.view.joint p.raw p.inputs (Draw.experiment μ v q t l)
    (fun z y => some (s.tag (p.record z y) i))

theorem test (hμ : μ.Normal) (hv : ∀ b, (v b).Normal) (ω : Ω) (f : D → ℝ) :
    (p.observation μ v s i).test ω f =
      p.view.mass ω * (s.report μ v (p.code ω) i).avg f := by
  rw [observation,Section.joint_test]
  simp only [p.record_truth,Option.elim_some]
  exact congrArg (p.view.mass ω * ·)
    (s.marginal μ v p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂ p.u hμ hv i f)

end PairInputs

namespace Target
variable {k k' : Fin (Full.cap m)}
  (A : Origin P Ω k) (B : Origin P Ω k') (p p' : Policy)
  (s : Scope k) (s' : Scope k') (ht : t ≤ d) (hl : l ≤ d)
  (ha : d ≤ m-k.val/2) (hb : d ≤ m-k'.val/2)
  (gate : Ω → Prop) (header : Fin 4 → Context n m P r)
  (cut cut' : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots (2^d) t l))
  [∀ b, Nonempty (I ↪ Child (2^d) t l b)]
  (μ : Law Bool) (v : Bool → Law X)
  (store : Data A B s s' → Store D X I C (2^d) t l) (i : Port)

def observe :=
  Layout.Choices.merge (fun z : Data A B s s' =>
    (batch A B p p' s s' ht hl ha hb gate header cut cut' u z).observation μ v (store z) i)

theorem observe_test (hμ : μ.Normal) (hv : ∀ b, (v b).Normal) (ω : Ω) (f : D → ℝ) :
    (observe A B p p' s s' ht hl ha hb gate header cut cut' u μ v store i).test ω f =
      if gate ω then
        ((store (selected A B p p' s s' ω)).report μ v
          (label A B p p' hl ha hb cut cut' ω) i).avg f else 0 := by
  rw [observe,Layout.Choices.merge_test,
    sum_eq_single_of_mem (selected A B p p' s s' ω) (mem_univ _)]
  · rw [PairInputs.test _ _ _ _ _ hμ hv,batch_mass,batch_code]
    by_cases h : gate ω
    · rw [if_pos ⟨h,rfl⟩,one_mul,if_pos h]
    rw [if_neg (fun e => h e.1),zero_mul,if_neg h]
  intro z _ hz
  rw [PairInputs.test _ _ _ _ _ hμ hv,batch_mass,if_neg (fun e => hz e.2),zero_mul]

end Target
end
end IntervalSums.Upper.NamedKey.GridFit
