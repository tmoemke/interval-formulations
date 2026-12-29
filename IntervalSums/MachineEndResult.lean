/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramFull
public import IntervalSums.MachineEndPrepare

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A common output specification for the two endpoint regimes -/
namespace IntervalSums.Machine.GramLP.Endpoint
open Lower Upper Signed.Gram Signed.Gram.Parameters
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


open Mixed

def Result {S A I Z : Type} {n : ℕ} [Fintype S] [Fintype A] [Fintype I] [Nonempty I]
    [Fintype Z] [DecidableEq A] [DecidableEq Z] (p : Request S A I Z n) (K : ℕ) (out : Tape) :=
  ∃ M : Printed n A Z, Carries p.aa p.zs M out ∧
    Approx (fun z => (p.P.addr z).index) p.μ p.power.real p.ε (jointHull p.P) M.region ∧
    (M.size:ℝ) ≤ count p K


variable {ι : Type} {R n K : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (Z i)]
    [∀ i, DecidablePred (p i).P.initial] [∀ i, DecidablePred (p i).P.final]
    [∀ i j s a t, Decidable ((p i).P.transition j s a t)]

theorem ordinary (he : Evaluates p)
    (hμ : ∀ i j, 0 < (p i).μ j) (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (choice p K i) (p i).ε))
    (hd : ∀ i, special (p i) (K i) = false) :
    ∃ out, PT R x out ∧ ∀ i, Result (p i) (K i) (out i) := by
  have hb := original_bound hu hd
  obtain ⟨v,hv⟩ := verified he hμ hs hn
  obtain ⟨out,ht,ho⟩ := matrix_pt h hb (readers he (fun i j => (hμ i j).le) hn h hb)
  refine ⟨out,ht,fun i => ?_⟩
  have hm := (hv 0 i).1
  exact ⟨_,ho i,hm.1,hm.2.1.trans (original_count _ _ (hd i))⟩

omit [∀ i, Fintype (S i)] in
theorem modified
    (he : Evaluates p) (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input)) (hK : PT R x (fun i => field (K i)))
    (hu : Bound R (fun i => expansion (n i) (choice p K i) (p i).ε))
    (hd : ∀ i, special (p i) (K i) = true) :
    ∃ out, PT R x out ∧ ∀ i, Carries (p i).aa (p i).zs
      ((revised (p i) (K i)).matrix (mass (p i) (K i))) (out i) := by
  have hb := revised_bound hu hd
  have ht := revised_pt h hK
  exact matrix_pt (p := fun i => revised (p i) (K i)) ht hb
    (readers (revised_eval (K := K) he) (fun i => mass (p i) (K i)) hn ht hb)

end
end IntervalSums.Machine.GramLP.Endpoint
