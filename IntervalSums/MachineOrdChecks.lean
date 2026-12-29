/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local tests for decorated productions

The tests use only the input data, the physical cut indices, the
level, and the relevant tags. Each compiled test is uniform over
the additional indices introduced by reading a candidate.
-/
namespace IntervalSums.Machine
open Catalog Ordinary Protocol

variable {ι : Type} {R n H D m : ι → ℕ} {x y : ι → Tape}
    {A S : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {W : (i : ι) → Decorated.Rules (Tag (n i) (m i))}
    {a b c : (i : ι) → Option (Tag (n i) (m i))}

structure OrdPT.Checks (R : ι → ℕ) (x : ι → Tape)
    (W : (i : ι) → Decorated.Rules (Tag (n i) (m i))) : Prop where
  root : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (b : (i : κ) → Tag (n (ix i)) (m (ix i))),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => tag (b i)) →
    TestsPT (R ∘ ix) y (fun i => (W (ix i)).root (b i))
  leaf : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (l u : κ → ℕ) (b : (i : κ) → Tag (n (ix i)) (m (ix i))),
    (∀ i, l i ≤ n (ix i)) → (∀ i, u i ≤ n (ix i)+1) →
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => ticks (l i)) →
    PT (R ∘ ix) y (fun i => ticks (u i)) →
    PT (R ∘ ix) y (fun i => tag (b i)) →
    TestsPT (R ∘ ix) y (fun i => (W (ix i)).leaf (l i) (u i) (b i))
  node : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
    (h l j u : κ → ℕ) (b : (i : κ) → Tag (n (ix i)) (m (ix i)))
    (p q : (i : κ) → Option (Tag (n (ix i)) (m (ix i)))),
    (∀ i, l i ≤ n (ix i)) → (∀ i, j i ≤ n (ix i)+1) → (∀ i, u i ≤ n (ix i)+1) →
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => ticks (h i)) →
    PT (R ∘ ix) y (fun i => ticks (l i)) →
    PT (R ∘ ix) y (fun i => ticks (j i)) →
    PT (R ∘ ix) y (fun i => ticks (u i)) →
    PT (R ∘ ix) y (fun i => tag (b i)) →
    PT (R ∘ ix) y (fun i => opt Catalog.tag (p i)) →
    PT (R ∘ ix) y (fun i => opt Catalog.tag (q i)) →
    TestsPT (R ∘ ix) y (fun i => (W (ix i)).node (h i) (l i) (j i) (u i) (b i) (p i) (q i))

theorem OrdPT.Checks.pull {κ : Type} (h : Checks R x W) (f : κ → ι) :
    Checks (R ∘ f) (x ∘ f) (fun j => W (f j)) where
  root ix := h.root (f ∘ ix)
  leaf ix := h.leaf (f ∘ ix)
  node ix := h.node (f ∘ ix)

theorem OrdPT.Checks.comp (h : Checks R x W) (g : PT R y x) : Checks R y W where
  root ix z b gz := h.root ix z b (gz.comp (g.pull ix))
  leaf ix z l u b hl hu gz := h.leaf ix z l u b hl hu (gz.comp (g.pull ix))
  node ix z t l j u b p q hl hj hu gz := h.node ix z t l j u b p q hl hj hu (gz.comp (g.pull ix))

theorem OrdPT.existsNone {B : Type} (P : B → Prop) : ¬∃ b, none = some b ∧ P b := by simp
theorem OrdPT.existsSome {B : Type} (P : B → Prop) (b : B) : P b ↔ ∃ c, some b = some c ∧ P c := by simp

theorem OrdPT.Checks.label (h : Checks R x W)
    (ha : PT R x (fun i => opt Catalog.tag (a i))) :
    TestsPT R x (fun i => ∃ b, a i = some b ∧ (W i).root b) := by
  apply ha.byOption
  · intro κ ix ea
    exact PT.falseBit (ha.input.pull ix) (fun i => by simp only [ea]; exact OrdPT.existsNone _)
  · intro κ ix b ea hb
    exact (h.root ix _ b (PT.id hb.input) hb).iffBit (fun i => by simp only [ea]; exact OrdPT.existsSome _ _)

theorem PT.ordNone (ha : PT R x (fun i => opt Catalog.tag (a i))) :
    TestsPT R x (fun i => a i = none) :=
  (ha.same (PT.const ha.input [false])).eq (fun i => by
    dsimp only
    cases a i <;> simp [opt])

theorem PT.ordSome (ha : PT R x (fun i => opt Catalog.tag (a i))) :
    TestsPT R x (fun i => a i ≠ none) :=
  (ha.ordNone.ite (PT.const ha.input [false]) (PT.const ha.input [true])).eq
    (fun i => by by_cases h : a i = none <;> simp [h])

open Words.Dimensions

theorem PT.nextTicks {k : ι → ℕ} (h : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => ticks (k i+1)) :=
  tick_add h (b := fun _ => 1) (PT.const h.input _)

theorem OrdPT.Checks.entry (h : Checks R x W)
    (hs : PT R x (fun i => state (e i) (s i)))
    (ha : PT R x (fun i => opt Catalog.tag (a i))) :
    TestsPT R x (fun i => (W i).entry (s i) (a i)) := by
  apply ha.byOption
  · intro κ ix ea
    exact PT.trueBit (ha.input.pull ix) (fun i => by simp [ea,Decorated.Rules.entry])
  · intro κ ix b ea hb
    exact (h.leaf ix _ _ _ b (fun i => Nat.le_of_lt_succ (s (ix i)).lo.isLt)
      (fun i => (s (ix i)).hi.isLt) (PT.id hb.input)
      (hs.ordLo.pull ix) (hs.ordHi.nextTicks.pull ix) hb).iffBit
      (fun i => by simp [ea,Decorated.Rules.entry])

def OrdPT.testNode {B V : Type} {n H D : ℕ} (W : Decorated.Rules B)
    (s : State n H D V) (j : ℕ) (a b c : Option B) :=
  ∃ x, a = some x ∧ W.node s.level.val s.lo.val j (s.hi.val+1) x b c

theorem OrdPT.Checks.testNode {j : ι → ℕ} (h : Checks R x W)
    (hj : ∀ i, j i ≤ n i+1)
    (hs : PT R x (fun i => state (e i) (s i)))
    (gj : PT R x (fun i => ticks (j i)))
    (ha : PT R x (fun i => opt Catalog.tag (a i))) (hb : PT R x (fun i => opt Catalog.tag (b i)))
    (hc : PT R x (fun i => opt Catalog.tag (c i))) :
    TestsPT R x (fun i => OrdPT.testNode (W i) (s i) (j i) (a i) (b i) (c i)) := by
  apply ha.byOption
  · intro κ ix ea
    exact PT.falseBit (ha.input.pull ix) (fun i => by simp only [ea]; exact OrdPT.existsNone _)
  · intro κ ix d ea hd
    exact (h.node ix _ _ _ _ _ d _ _ (fun i => Nat.le_of_lt_succ (s (ix i)).lo.isLt)
      (fun i => hj (ix i)) (fun i => (s (ix i)).hi.isLt) (PT.id hd.input)
      (hs.ordLevel.pull ix) (hs.ordLo.pull ix) (gj.pull ix)
      (hs.ordHi.nextTicks.pull ix) hd (hb.pull ix) (hc.pull ix)).iffBit
      (fun i => by simp only [ea,OrdPT.testNode]; exact OrdPT.existsSome (fun z => (W (ix i)).node _ _ _ _ z (b (ix i)) (c (ix i))) (d i))

end IntervalSums.Machine
