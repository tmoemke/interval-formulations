/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSum
public import IntervalSums.MachineSingleTensor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The sum and complement of two individual readers -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

variable {j : (i : ι) → T i ⊕ Q i}

theorem bySum (h : PT R x (fun i => sumKey (e i) (f i) (j i)))
    (h0 : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → T (ix i)),
      (∀ i, j (ix i) = .inl (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => e (ix i) (v i)) →
      PT (R ∘ ix) (x ∘ ix) (y ∘ ix))
    (h1 : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → Q (ix i)),
      (∀ i, j (ix i) = .inr (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => f (ix i) (v i)) →
      PT (R ∘ ix) (x ∘ ix) (y ∘ ix)) :
    PT R x y := by
  apply PT.split (bit_pt h)
  · let ix := fun z : {i // (j i).isRight = false} => z.val
    have hex (z : {i // (j i).isRight = false}) : ∃ v, j (ix z) = .inl v := by
      have hh : (j (ix z)).isRight = false := z.property
      cases he : j (ix z) <;> simp [he] at hh ⊢
    choose v he using hex
    exact h0 ix v he ((h.pull ix).eq (z := fun i =>
      sumKey (e (ix i)) (f (ix i)) (.inl (v i))) (fun i => by rw [he])).right
  · let ix := fun z : {i // (j i).isRight = true} => z.val
    have hex (z : {i // (j i).isRight = true}) : ∃ v, j (ix z) = .inr v := by
      have hh : (j (ix z)).isRight = true := z.property
      cases he : j (ix z) <;> simp [he] at hh ⊢
    choose v he using hex
    exact h1 ix v he ((h.pull ix).eq (z := fun i =>
      sumKey (e (ix i)) (f (ix i)) (.inr (v i))) (fun i => by rw [he])).right


variable {V : ι → Type} {B : (i : ι) → Automaton (T i) (V i)}

theorem Prepared.plus (ha : Prepared R x e A) (hb : Prepared R x e B) :
    Prepared R x e (fun i => (A i).plus (B i)) := by
  obtain ⟨q,f,h⟩ := ha
  obtain ⟨r,g',g⟩ := hb
  refine ⟨fun i => sumOrder (q i) (r i),fun i => sumKey (f i) (g' i),?_⟩
  constructor
  · exact fun i => sum_inj (h.inj i) (g.inj i)
  · exact sumRows h.states g.states
  · intro κ ix y q hy hq
    apply Single.bySum hq
    · intro κ1 l q₀ eq hq0
      exact (h.final (ix ∘ l) _ _
        (hy.pull (l)) hq0).eq
          (fun i => by simp only [Function.comp_apply,eq,Automaton.plus]; rfl)
    · intro κ1 l q₀ eq hq0
      exact (g.final (ix ∘ l) _ _
        (hy.pull (l)) hq0).eq
          (fun i => by simp only [Function.comp_apply,eq,Automaton.plus]; rfl)
  · intro κ ix y t q hy ht hq
    apply Single.bySum hq
    · intro κ1 l q₀ eq hq0
      exact (h.leaf (ix ∘ l) _ _ _
        (hy.pull (l)) (ht.pull (l)) hq0).eq
          (fun i => by simp only [Function.comp_apply,eq,Automaton.plus]; rfl)
    · intro κ1 l q₀ eq hq0
      exact (g.leaf (ix ∘ l) _ _ _
        (hy.pull (l)) (ht.pull (l)) hq0).eq
          (fun i => by simp only [Function.comp_apply,eq,Automaton.plus]; rfl)
  · intro κ ix y t q a hy ht hq ha
    apply Single.bySum hq
    · intro κ1 l q₀ eq hq0
      apply Single.bySum (ha.pull (l))
      · intro κ2 m a₀ ea ha0
        exact (h.unary (ix ∘ l ∘ m) _ _ _ _
          (hy.pull (l ∘ m)) (ht.pull (l ∘ m)) (hq0.pull (m)) ha0).eq
            (fun i => by simp only [Function.comp_apply,eq,ea,Automaton.plus]; rfl)
      · intro κ2 m a₀ ea ha0
        exact (PT.const ha0.input (ratField 0)).eq
          (fun i => by simp only [Function.comp_apply,eq,ea,Automaton.plus]; rfl)
    · intro κ1 l q₀ eq hq0
      apply Single.bySum (ha.pull (l))
      · intro κ2 m a₀ ea ha0
        exact (PT.const ha0.input (ratField 0)).eq
          (fun i => by simp only [Function.comp_apply,eq,ea,Automaton.plus]; rfl)
      · intro κ2 m a₀ ea ha0
        exact (g.unary (ix ∘ l ∘ m) _ _ _ _
          (hy.pull (l ∘ m)) (ht.pull (l ∘ m)) (hq0.pull (m)) ha0).eq
            (fun i => by simp only [Function.comp_apply,eq,ea,Automaton.plus]; rfl)
  · intro κ ix y t q a b hy ht hq ha hb
    apply Single.bySum hq
    · intro κ1 l q₀ eq hq0
      apply Single.bySum (ha.pull (l))
      · intro κ2 m a₀ ea ha0
        apply Single.bySum (hb.pull (l ∘ m))
        · intro κ3 d b₀ eb hb0
          simp only [Function.comp_apply] at eb
          exact (h.split (ix ∘ l ∘ m ∘ d) _ _ _ _ _
            (hy.pull (l ∘ m ∘ d)) (ht.pull (l ∘ m ∘ d)) (hq0.pull (m ∘ d)) (ha0.pull (d)) hb0).eq
              (fun i => by simp only [Function.comp_apply,eq,ea,eb,Automaton.plus]; rfl)
        · intro κ3 d b₀ eb hb0
          simp only [Function.comp_apply] at eb
          exact (PT.const hb0.input (ratField 0)).eq
            (fun i => by simp only [Function.comp_apply,eq,ea,eb,Automaton.plus]; rfl)
      · intro κ2 m a₀ ea ha0
        exact (PT.const ha0.input (ratField 0)).eq
          (fun i => by simp only [Function.comp_apply,eq,ea,Automaton.plus]; rfl)
    · intro κ1 l q₀ eq hq0
      apply Single.bySum (ha.pull (l))
      · intro κ2 m a₀ ea ha0
        exact (PT.const ha0.input (ratField 0)).eq
          (fun i => by simp only [Function.comp_apply,eq,ea,Automaton.plus]; rfl)
      · intro κ2 m a₀ ea ha0
        apply Single.bySum (hb.pull (l ∘ m))
        · intro κ3 d b₀ eb hb0
          simp only [Function.comp_apply] at eb
          exact (PT.const hb0.input (ratField 0)).eq
            (fun i => by simp only [Function.comp_apply,eq,ea,eb,Automaton.plus]; rfl)
        · intro κ3 d b₀ eb hb0
          simp only [Function.comp_apply] at eb
          exact (g.split (ix ∘ l ∘ m ∘ d) _ _ _ _ _
            (hy.pull (l ∘ m ∘ d)) (ht.pull (l ∘ m ∘ d)) (hq0.pull (m ∘ d)) (ha0.pull (d)) hb0).eq
              (fun i => by simp only [Function.comp_apply,eq,ea,eb,Automaton.plus]; rfl)

end IntervalSums.Machine.Single
