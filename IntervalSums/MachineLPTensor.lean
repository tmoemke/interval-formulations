/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPPi
public import IntervalSums.MachineSingleSigma

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous execution of an input-dependent family of readers

A state is a vector, with one field for each reader. On each tuple,
all readers see the same label. The product of their local coefficients
is computed by a fold on that vector.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

set_option maxHeartbeats 800000
variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}
    {T J : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → J i → Tape} {js : (i : ι) → Input (J i)}
    {Q : (i : ι) → J i → Type}
    {A : (i : ι) → ∀ j, Automaton (T i) (Q i j)}
    {qs : (z : Sigma J) → Input (Q z.1 z.2)}
    {g : (z : Sigma J) → Q z.1 z.2 → Tape}
    [∀ i, DecidableEq (J i)] [∀ i, Fintype (J i)] [∀ i j, Fintype (Q i j)]

def prodName (js : (i : ι) → Input (J i)) (g : (z : Sigma J) → Q z.1 z.2 → Tape)
    (i : ι) := Factor.key (js i) (fun j => g ⟨i,j⟩)

theorem product_states (h : SumLocal R x e f A qs g)
    (hj : PT R x (fun i => table (f i) (js i).data))
    (hb : Machine.Bound R (fun i => Fintype.card (∀ j, Q i j))) :
    PT R x (fun i => table (prodName js g i)
      (Factor.order (js i) (fun j => qs ⟨i,j⟩)).data) := by
  let l := fun i => (js i).data
  let k := fun j : StepIndex l => (⟨j.1,record l j⟩ : Sigma J)
  apply PT.functionRows (g := fun i j => g ⟨i,j⟩) _ hb
  exact hj.tabulate _ (h.states.pull k)

omit [∀ i, Fintype (J i)] [∀ i j, Fintype (Q i j)] in
theorem prod_field {κ : Type} {y : κ → Tape} (ix : κ → ι)
    (hj : PT R x (fun i => table (f i) (js i).data)) (hf : ∀ i, Function.Injective (f i))
    (u : (i : κ) → ∀ j, Q (ix i) j)
    (hy : PT (R ∘ ix) y (x ∘ ix))
    (hu : PT (R ∘ ix) y (fun i => prodName js g (ix i) (u i)))
    (j : (i : κ) → J (ix i)) (hj' : PT (R ∘ ix) y (fun i => f (ix i) (j i))) :
    PT (R ∘ ix) y (fun i => g ⟨ix i,j i⟩ (u i (j i))) := by
  have n := (hy.comp (hj.pull ix)).number hj' (fun i => hf (ix i))
  unfold prodName Factor.key at hu
  exact hu.nth n (v := j) (fun i => List.getElem?_idxOf ((js (ix i)).complete _))

omit [∀ i, DecidableEq (J i)] in
theorem product_values {κ : Type} {y : κ → Tape} (ix : κ → ι)
    (hj : PT R x (fun i => table (f i) (js i).data))
    (hy : PT (R ∘ ix) y (x ∘ ix))
    (v : (i : κ) → J (ix i) → ℚ)
    (body : ∀ {κ' : Type} (a : κ' → κ) (z : κ' → Tape)
      (j : (i : κ') → J (ix (a i))),
      PT ((R ∘ ix) ∘ a) z (y ∘ a) →
      PT ((R ∘ ix) ∘ a) z (fun i => f (ix (a i)) (j i)) →
      PT ((R ∘ ix) ∘ a) z (fun i => ratField (v (a i) (j i)))) :
    PT (R ∘ ix) y (fun i => ratField (∏ j, v i j)) := by
  have h := hy.comp (hj.pull ix)
  let l := fun i => (js (ix i)).data
  exact PT.prodInput (fun i => js (ix i)) h v
    (body (fun j : StepIndex l => j.1) _ (record l) h.localInput.right h.localInput.left)

theorem Prepared.productOf (hj : PT R x (fun i => table (f i) (js i).data))
    (hf : ∀ i, Function.Injective (f i)) (h : Family R x e f A)
    (hb : Machine.Bound R (fun i => Fintype.card (∀ j, Q i j))) :
    Prepared R x e (fun i => Automaton.productOf (A i)) := by
  obtain ⟨qs,g,h⟩ := h
  refine ⟨fun i => Factor.order (js i) (fun j => qs ⟨i,j⟩),prodName js g,?_⟩
  constructor
  · exact fun i => Factor.key_inj (js i) (fun j => h.inj ⟨i,j⟩)
  · exact product_states h hj hb
  · intro κ ix y u hy hu
    apply product_values ix hj hy (fun i j => (A (ix i) j).final (u i j))
    intro κ' l z j hz hj'
    have h₀ := hz.comp (hy.pull l)
    exact h.final (fun i => ⟨ix (l i),j i⟩) _ _ (hj'.pair h₀)
      (prod_field (ix ∘ l) hj hf _ h₀ (hz.comp (hu.pull l)) j hj')
  · intro κ ix y t u hy ht hu
    apply product_values ix hj hy (fun i j => (A (ix i) j).leaf (t i) (u i j))
    intro κ' l z j hz hj'
    have h₀ := hz.comp (hy.pull l)
    exact h.leaf (fun i => ⟨ix (l i),j i⟩) _ _ _ (hj'.pair h₀) (hz.comp (ht.pull l))
      (prod_field (ix ∘ l) hj hf _ h₀ (hz.comp (hu.pull l)) j hj')
  · intro κ ix y t u a hy ht hu ha
    apply product_values ix hj hy (fun i j => (A (ix i) j).unary (t i) (u i j) (a i j))
    intro κ' l z j hz hj'
    have h₀ := hz.comp (hy.pull l)
    exact h.unary (fun i => ⟨ix (l i),j i⟩) _ _ _ _ (hj'.pair h₀) (hz.comp (ht.pull l))
      (prod_field (ix ∘ l) hj hf _ h₀ (hz.comp (hu.pull l)) j hj')
      (prod_field (ix ∘ l) hj hf _ h₀ (hz.comp (ha.pull l)) j hj')
  · intro κ ix y t u a b hy ht hu ha hb
    apply product_values ix hj hy (fun i j => (A (ix i) j).split (t i) (u i j) (a i j) (b i j))
    intro κ' l z j hz hj'
    have h₀ := hz.comp (hy.pull l)
    exact h.split (fun i => ⟨ix (l i),j i⟩) _ _ _ _ _ (hj'.pair h₀) (hz.comp (ht.pull l))
      (prod_field (ix ∘ l) hj hf _ h₀ (hz.comp (hu.pull l)) j hj')
      (prod_field (ix ∘ l) hj hf _ h₀ (hz.comp (ha.pull l)) j hj')
      (prod_field (ix ∘ l) hj hf _ h₀ (hz.comp (hb.pull l)) j hj')

end IntervalSums.Machine.Single
