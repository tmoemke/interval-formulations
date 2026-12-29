/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalog
public import IntervalSums.MachinePathProject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Branching on encoded rule candidates

A control identifies each move and the arity of each branch before
dispatch. The index used in each case records the corresponding
equality, including the values read from the tape.
-/
namespace IntervalSums.Machine
open Catalog Ordinary

variable {ι : Type} {R n H D : ι → ℕ} {x y : ι → Tape}
    {A S : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {m : (i : ι) → Move (n i) (A i)}
    {b : (i : ι) → Flow.Branch (S i)}

theorem PT.byMove (h : PT R x (fun i => action (f i) (m i)))
    (hs : ∀ {κ : Type} (ix : κ → ι), (∀ v, m (ix v) = .stop) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix))
    (hl : ∀ {κ : Type} (ix : κ → ι), (∀ v, m (ix v) = .left) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix))
    (hr : ∀ {κ : Type} (ix : κ → ι), (∀ v, m (ix v) = .right) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix))
    (ht : ∀ {κ : Type} (ix : κ → ι) (j : (v : κ) → Fin (n (ix v))) (a : (v : κ) → A (ix v)),
      (∀ v, m (ix v) = .take (j v) (a v)) →
      PT (R ∘ ix) (x ∘ ix) (fun v => ticks (j v).val) →
      PT (R ∘ ix) (x ∘ ix) (fun v => f (ix v) (a v)) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix)) :
    PT R x y := by
  let stop := fun i => action (f i) (m i) == [false]
  let left := fun i => action (f i) (m i) == [true,false]
  let right := fun i => action (f i) (m i) == [true,true,false]
  apply (h.same (PT.const h.input [false])).split
  case ht =>
    apply hs Subtype.val
    intro v
    have hh : stop v.val = true := v.property
    unfold stop at hh
    cases he : m v.val <;> simp [he,action] at hh ⊢
  let i1 := fun v : {i // stop i = false} => v.val
  apply ((h.pull i1).same (PT.const (h.input.pull i1) [true,false])).split
  case ht =>
    apply hl (i1 ∘ Subtype.val)
    intro v
    have hh : left (i1 v.val) = true := v.property
    unfold left at hh
    change m (i1 v.val) = _
    cases he : m (i1 v.val) <;> simp [he,action] at hh ⊢
  let i2 := fun v : {s // left (i1 s) = false} => i1 v.val
  apply ((h.pull i2).same (PT.const (h.input.pull i2) [true,true,false])).split
  case ht =>
    apply hr (i2 ∘ Subtype.val)
    intro v
    have hh : right (i2 v.val) = true := v.property
    unfold right at hh
    change m (i2 v.val) = _
    cases he : m (i2 v.val) <;> simp [he,action] at hh ⊢
  let ix := fun v : {s // right (i2 s) = false} => i2 v.val
  have hex (v : {s // right (i2 s) = false}) : ∃ j a, m (ix v) = .take j a := by
    have h₁ : stop (ix v) = false := v.val.val.property
    have h₂ : left (ix v) = false := v.val.property
    have h₃ : right (ix v) = false := v.property
    unfold stop at h₁
    unfold left at h₂
    unfold right at h₃
    cases he : m (ix v) <;> simp [he,action] at h₁ h₂ h₃ ⊢
  choose j a he using hex
  have htape := (h.pull ix).eq (z := fun v => action (f (ix v)) (.take (j v) (a v)))
    (fun v => by rw [he])
  simp only [action,fin] at htape
  have hh := Path.Project.strip (Path.Project.strip (Path.Project.strip htape))
  exact ht ix j a he hh.left hh.right

theorem PT.byOption {o : (i : ι) → Option (S i)}
    (h : PT R x (fun i => opt (e i) (o i)))
    (hn : ∀ {κ : Type} (ix : κ → ι), (∀ v, o (ix v) = none) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix))
    (hs : ∀ {κ : Type} (ix : κ → ι) (s : (v : κ) → S (ix v)),
      (∀ v, o (ix v) = some (s v)) →
      PT (R ∘ ix) (x ∘ ix) (fun v => e (ix v) (s v)) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix)) :
    PT R x y := by
  have ha := (h.same (PT.const h.input [false])).eq (z := fun i => [(o i).isNone])
    (fun i => by cases o i <;> simp [opt])
  apply ha.split
  · let ix := fun v : {i // (o i).isNone = false} => v.val
    have hex (v : {i // (o i).isNone = false}) : ∃ a, o (ix v) = some a :=
      Option.isSome_iff_exists.mp (by exact Option.isSome_iff_ne_none.mpr (fun he => by have hu : (o (ix v)).isNone = false := v.property; rw [he] at hu; contradiction))
    choose a he using hex
    exact hs ix a he (Path.Project.strip ((h.pull ix).eq (fun v => by rw [he]; rfl)))
  · exact hn Subtype.val (fun v => Option.isNone_iff_eq_none.mp v.property)

theorem PT.byBranch (h : PT R x (fun i => branch (e i) (b i)))
    (hl : ∀ {κ : Type} (ix : κ → ι), (∀ v, b (ix v) = .leaf) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix))
    (hu : ∀ {κ : Type} (ix : κ → ι) (s : (v : κ) → S (ix v)),
      (∀ v, b (ix v) = .unary (s v)) →
      PT (R ∘ ix) (x ∘ ix) (fun v => e (ix v) (s v)) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix))
    (hs : ∀ {κ : Type} (ix : κ → ι) (s t : (v : κ) → S (ix v)),
      (∀ v, b (ix v) = .split (s v) (t v)) →
      PT (R ∘ ix) (x ∘ ix) (fun v => e (ix v) (s v)) →
      PT (R ∘ ix) (x ∘ ix) (fun v => e (ix v) (t v)) → PT (R ∘ ix) (x ∘ ix) (y ∘ ix)) :
    PT R x y := by
  unfold branch at h
  apply h.byOption
  · intro κ ix he
    exact hl ix (fun v => branchCode_inj (he v))
  · intro κ ix l he g
    unfold pairKey at g
    apply g.right.byOption
    · intro ε ix' he'
      apply hu (ix ∘ ix') (fun v => (l (ix' v)).1) _ (g.left.pull ix')
      intro v
      apply branchCode_inj
      apply (he (ix' v)).trans
      exact congrArg (fun o => some ((l (ix' v)).1,o)) (he' v)
    · intro ε ix' t he' f'
      apply hs (ix ∘ ix') (fun v => (l (ix' v)).1) t _ (g.left.pull ix') f'
      intro v
      apply branchCode_inj
      apply (he (ix' v)).trans
      exact congrArg (fun o => some ((l (ix' v)).1,o)) (he' v)

end IntervalSums.Machine
