/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPTensor
public import IntervalSums.MachineSingleBlock
public import IntervalSums.MachineSingleOps
public import IntervalSums.MachineGramHeaders
public import IntervalSums.GramReadyClosed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Local Boolean predicates for the header automata -/
namespace IntervalSums.Machine
open Single
open Enumerate (Input)

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

theorem PT.fixedMap {A : Type} [Fintype A] {a : ι → A} {e : A → Tape}
    (h : PT R x (fun i => e (a i))) (he : Function.Injective e) (out : A → Tape) :
    PT R x (fun i => out (a i)) := by
  classical
  let l : Input A := ⟨Finset.univ.toList,Finset.nodup_toList _,by simp⟩
  have g : PT R x (fun _ => assoc e out l.data) := PT.const h.input _
  exact g.ordAt (ys := fun _ => l) h (fun _ => he)

theorem PT.boolRat {b : ι → Bool} (h : PT R x (fun i => [b i])) :
    PT R x (fun i => ratField (if b i then 1 else 0)) :=
  (h.ite (PT.const h.input (ratField 1)) (PT.const h.input (ratField 0))).eq
    (fun i => by cases b i <;> rfl)

theorem PT.testRat {p : ι → Prop} [∀ i, Decidable (p i)]
    (h : PT R x (fun i => [decide (p i)])) :
    PT R x (fun i => ratField (if p i then 1 else 0)) :=
  h.decRat (a := fun _ => 1) (b := fun _ => 0) (PT.const h.input _) (PT.const h.input _)

theorem PT.caseTape {p : ι → Prop} [∀ i, Decidable (p i)] {y z : ι → Tape}
    (h : PT R x (fun i => [decide (p i)])) (a : PT R x y) (b : PT R x z) :
    PT R x (fun i => if p i then y i else z i) :=
  (h.ite a b).eq (fun i => by simp)

theorem PT.boolAnd {a b : ι → Bool}
    (ha : PT R x (fun i => [a i])) (hb : PT R x (fun i => [b i])) :
    PT R x (fun i => [a i && b i]) :=
  (ha.ite hb (PT.const ha.input [false])).eq (fun i => by cases a i <;> rfl)

namespace Single

variable {T J : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → J i → Tape} {js : (i : ι) → Input (J i)}

theorem Ready.select {b : ι → Bool} {a : (i : ι) → Signed.Gram.Test (T i)}
    (h : PT R x (fun i => [b i]))
    (hf : Ready (fun z : {i // b i = false} => R z) (fun z => x z)
      (fun z => e z) (fun z => a z))
    (ht : Ready (fun z : {i // b i = true} => R z) (fun z => x z)
      (fun z => e z) (fun z => a z)) :
    Ready R x e a := Prepared.select h hf ht

theorem Ready.choose {p : ι → Prop} [∀ i, Decidable (p i)]
    {a b : (i : ι) → Signed.Gram.Test (T i)}
    (h : PT R x (fun i => [decide (p i)])) (ha : Ready R x e a) (hb : Ready R x e b) :
    Ready R x e (fun i => if p i then a i else b i) := by
  apply Ready.select h
  · have hf (z : {i // decide (p i) = false}) : ¬ p z := of_decide_eq_false z.property
    simp only [hf,if_false]
    exact hb.pull Subtype.val
  · have ht (z : {i // decide (p i) = true}) : p z := of_decide_eq_true z.property
    simp only [ht,if_true]
    exact ha.pull Subtype.val

theorem Ready.allOf [∀ i, DecidableEq (J i)] [∀ i, Fintype (J i)]
    {B : (i : ι) → J i → Signed.Gram.Test (T i)}
    (h : PT R x (fun i => table (f i) (js i).data)) (hf : ∀ i, Function.Injective (f i))
    (hb : Bound R (fun i => (Signed.Gram.Test.allOf (B i)).states))
    (localTest : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : (i : κ) → J (ix i)),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => f (ix i) (j i)) →
      Ready (R ∘ ix) y (fun i => e (ix i)) (fun i => B (ix i) (j i))) :
    Ready R x e (fun i => Signed.Gram.Test.allOf (B i)) :=
  Prepared.productOf (e := e) (A := fun i j => (B i j).read) h hf
    (Family.intro (B := fun i j => (B i j).read) h localTest) hb

end Single

namespace Gate
variable {p q : ι → ℕ → ℕ → Bool}

structure Range (R : ι → ℕ) (x : ι → Tape) (p : ι → ℕ → ℕ → Bool) : Prop where
  run : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (l r : κ → ℕ),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => ticks (l i)) → PT (R ∘ ix) y (fun i => ticks (r i)) →
    PT (R ∘ ix) y (fun i => [p (ix i) (l i) (r i)])

theorem Range.fixed (b : Bool) : Range R x (fun _ _ _ => b) :=
  ⟨fun _ _ _ _ hy _ _ => PT.const hy.input _⟩

theorem Range.pull {κ : Type} (h : Range R x p) (ix : κ → ι) :
    Range (R ∘ ix) (x ∘ ix) (fun i => p (ix i)) :=
  ⟨fun j => h.run (ix ∘ j)⟩

theorem Range.comp {y : ι → Tape} (h : Range R x p) (g : PT R y x) : Range R y p :=
  ⟨fun ix _ _ _ hy => h.run ix _ _ _ (hy.comp (g.pull ix))⟩

theorem Range.eval {l r : ι → ℕ} (h : Range R x p) (hl : PT R x (fun i => ticks (l i)))
    (hr : PT R x (fun i => ticks (r i))) : PT R x (fun i => [p i (l i) (r i)]) :=
  h.run id _ l r (PT.id hl.input) hl hr

theorem Range.choose {b : ι → Bool} (h : PT R x (fun i => [b i]))
    (hp : Range R x p) (hq : Range R x q) :
    Range R x (fun i => if b i then p i else q i) := by
  constructor
  intro κ ix y l r hy hl hr
  exact ((hy.comp (h.pull ix)).ite (hp.run ix y l r hy hl hr) (hq.run ix y l r hy hl hr)).eq
    (fun j => by cases b (ix j) <;> rfl)

end Gate
end IntervalSums.Machine
