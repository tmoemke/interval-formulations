/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSigma

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite sum of readers

The first component of a state identifies the summand. All children
must have that same summand. Only after comparing their identifiers
does the machine apply the local algorithm for the parent.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T J : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → J i → Tape} {js : (i : ι) → Input (J i)}
    {Q : (i : ι) → J i → Type}
    {A : (i : ι) → ∀ j, Automaton (T i) (Q i j)}
    {qs : (z : Sigma J) → Input (Q z.1 z.2)}
    {g : (z : Sigma J) → Q z.1 z.2 → Tape}


theorem dependent_zero {p : ι → Prop} [∀ i, Decidable (p i)]
    (h : PT R x (fun i => [decide (p i)])) (v : (i : ι) → p i → ℚ)
    (g : ∀ {κ : Type} (ix : κ → ι) (hp : ∀ j, p (ix j)),
      PT (R ∘ ix) (x ∘ ix) (fun j => ratField (v (ix j) (hp j)))) :
    PT R x (fun i => ratField (if a : p i then v i a else 0)) := by
  apply h.split
  · exact (PT.const (h.input.pull Subtype.val) (ratField 0)).eq
      (fun z => by rw [dif_neg (of_decide_eq_false z.property)])
  · exact (g Subtype.val (fun z => of_decide_eq_true z.property)).eq
      (fun z => by rw [dif_pos (of_decide_eq_true z.property)])

variable [∀ i, DecidableEq (J i)]

theorem Prepared.sumOf (hj : PT R x (fun i => table (f i) (js i).data))
    (hf : ∀ i, Function.Injective (f i)) (h : Family R x e f A) :
    Prepared R x e (fun i => Automaton.sumOf (A i)) := by
  obtain ⟨qs,g,h⟩ := h
  refine ⟨fun i => sigmaOrder (js i) (fun j => qs ⟨i,j⟩),sumName f g,?_⟩
  constructor
  · exact fun i => sigma_inj (hf i) (fun j => h.inj ⟨i,j⟩)
  · exact sum_states h hj
  · intro κ ix y u hy hu
    unfold sumName sigmaKey at hu
    exact h.final (fun i => ⟨ix i,(u i).1⟩) y (fun i => (u i).2) (hu.left.pair hy) hu.right
  · intro κ ix y t u hy ht hu
    unfold sumName sigmaKey at hu
    exact h.leaf (fun i => ⟨ix i,(u i).1⟩) y t (fun i => (u i).2)
      (hu.left.pair hy) ht hu.right
  · intro κ ix y t u a hy ht hu ha
    have ga := ha
    unfold sumName sigmaKey at hu ha
    have test := (ha.left.same hu.left).eq (z := fun i => [decide ((a i).1 = (u i).1)])
      (fun i => by simp only [List.cons.injEq,and_true]; apply Bool.eq_iff_iff.mpr; simp [(hf (ix i)).eq_iff])
    dsimp only [Automaton.sumOf]
    apply dependent_zero test
    intro κ' l hp
    have w := sum_cast (R := R) (Q := Q) (g := g) (f := f) (ix ∘ l) (fun i => a (l i)) (fun i => u (l i)) (ga.pull l) hp
    exact h.unary (fun i => ⟨ix (l i),(u (l i)).1⟩) _ _ _ _
      ((hu.left.pair hy).pull l) (ht.pull l) (hu.right.pull l) w
  · intro κ ix y t u a b hy ht hu ha hb
    have ga := ha
    have gb := hb
    unfold sumName sigmaKey at hu ha hb
    have left := (ha.left.same hu.left).eq (z := fun i => [decide ((a i).1 = (u i).1)])
      (fun i => by simp only [List.cons.injEq,and_true]; apply Bool.eq_iff_iff.mpr; simp [(hf (ix i)).eq_iff])
    have right := (hb.left.same hu.left).eq (z := fun i => [decide ((b i).1 = (u i).1)])
      (fun i => by simp only [List.cons.injEq,and_true]; apply Bool.eq_iff_iff.mpr; simp [(hf (ix i)).eq_iff])
    dsimp only [Automaton.sumOf]
    apply dependent_zero left
    intro κ' l hp
    apply dependent_zero (right.pull l)
    intro κ'' m hp'
    let r := l ∘ m
    have w := sum_cast (R := R) (Q := Q) (g := g) (f := f) (ix ∘ r) (fun i => a (r i)) (fun i => u (r i)) (ga.pull r)
      (fun i => hp (m i))
    have z := sum_cast (R := R) (Q := Q) (g := g) (f := f) (ix ∘ r) (fun i => b (r i)) (fun i => u (r i)) (gb.pull r) hp'
    exact h.split (fun i => ⟨ix (r i),(u (r i)).1⟩) _ _ _ _ _
      ((hu.left.pair hy).pull r) (ht.pull r) (hu.right.pull r) w z

end IntervalSums.Machine.Single
