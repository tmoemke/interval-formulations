/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Explicit names, enumeration and dispatch for disjoint unions -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

section
variable {U V : Type}

def sumKey (e : U → Tape) (f : V → Tape) : U ⊕ V → Tape
  | .inl u => Frame.encode [false] (e u)
  | .inr v => Frame.encode [true] (f v)

theorem sum_inj {e : U → Tape} {f : V → Tape} (he : Function.Injective e)
    (hf : Function.Injective f) : Function.Injective (sumKey e f) := by
  rintro (a|a) (b|b) h <;> simp [sumKey,Frame.encode,he.eq_iff,hf.eq_iff] at h ⊢
  · exact h
  · exact h

def sumOrder (u : Input U) (v : Input V) : Input (U ⊕ V) where
  data := u.data.map Sum.inl ++ v.data.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨u.nodup.map Sum.inl_injective,
      v.nodup.map Sum.inr_injective,?_⟩
    intro x h y g hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
    contradiction
  complete := by
    rintro (a|b)
    · exact List.mem_append_left _ (List.mem_map_of_mem (u.complete a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (v.complete b))

end

theorem sumRows {ts : (i : ι) → Input (T i)}
    (h : PT R x (fun i => table (e i) (ts i).data))
    (g : PT R x (fun i => table (f i) (qs i).data)) :
    PT R x (fun i => table (sumKey (e i) (f i)) (sumOrder (ts i) (qs i)).data) := by
  let k := fun i => sumKey (e i) (f i)
  have a := h.localInput
  have b := g.localInput
  have left := h.mapRows (f := k) (fun _ => Sum.inl) ((PT.const a.input [false]).pair a.left)
  have right := g.mapRows (f := k) (fun _ => Sum.inr) ((PT.const b.input [true]).pair b.left)
  exact (left.append right).eq (fun _ => (table_append ..).symm)

variable {j : (i : ι) → T i ⊕ Q i}

theorem bit_pt (h : PT R x (fun i => sumKey (e i) (f i) (j i))) :
    PT R x (fun i => [(j i).isRight]) := by
  let tail := fun i => Sum.elim (e i) (f i) (j i)
  have z := h.eq (z := fun i => Frame.encode [(j i).isRight] (tail i))
    (fun i => by dsimp only [tail]; cases j i <;> rfl)
  exact z.left


variable {V U : ι → Type} {t : (i : ι) → V i → Tape}
    {B : (i : ι) → Automaton (V i) (U i)}

theorem Prepared.bySum (h : PT R x (fun i => sumKey (e i) (f i) (j i)))
    (h0 : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → T (ix i)),
      (∀ i, j (ix i) = .inl (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => e (ix i) (v i)) →
      Prepared (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i)))
    (h1 : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → Q (ix i)),
      (∀ i, j (ix i) = .inr (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => f (ix i) (v i)) →
      Prepared (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i))) :
    Prepared R x t B := by
  apply Prepared.select (bit_pt h)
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

theorem Prepared.byOption {o : (i : ι) → Option (Q i)}
    (h : PT R x (fun i => Catalog.opt (f i) (o i)))
    (hn : ∀ {κ : Type} (ix : κ → ι), (∀ i, o (ix i) = none) →
      Prepared (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i)))
    (hs : ∀ {κ : Type} (ix : κ → ι) (v : (i : κ) → Q (ix i)),
      (∀ i, o (ix i) = some (v i)) →
      PT (R ∘ ix) (x ∘ ix) (fun i => f (ix i) (v i)) →
      Prepared (R ∘ ix) (x ∘ ix) (fun i => t (ix i)) (fun i => B (ix i))) :
    Prepared R x t B := by
  have hh := (h.same (PT.const h.input [false])).eq (z := fun i => [(o i).isNone])
    (fun i => by cases o i <;> simp [Catalog.opt])
  apply Prepared.select hh
  · let ix := fun z : {i // (o i).isNone = false} => z.val
    have hex (z : {i // (o i).isNone = false}) : ∃ v, o (ix z) = some v := by
      have hh : (o (ix z)).isNone = false := z.property
      cases he : o (ix z) <;> simp [he] at hh ⊢
    choose v he using hex
    exact hs ix v he (Path.Project.strip ((h.pull ix).eq (fun i => by rw [he]; rfl)))
  · exact hn Subtype.val (fun z => Option.isNone_iff_eq_none.mp z.property)

end IntervalSums.Machine.Single
