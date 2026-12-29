/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowObserve
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading adaptive tables in dependency order

A script assigns one answer to each slot. A request at a slot may
depend on earlier answers only. From any downward-closed set of
answered slots, the remaining possible scripts form the leaves of a
decision tree in the sense used by the flow projection.
-/

namespace IntervalSums.Comparison.Adaptive
open Finset Flow
noncomputable section
open Classical

variable {D A Q C : Type} [Fintype D] [DecidableEq D] [Fintype A]

abbrev Record (D Q A : Type) := D → Option (Q × A)

def Causal (time : D → ℕ) (f : (D → A) → D → Q) : Prop :=
  ∀ i x y, (∀ j, time j < time i → x j = y j) → f x i = f y i

def Closed (time : D → ℕ) (s : Finset D) : Prop :=
  ∀ i ∈ s, ∀ j, time j < time i → j ∈ s

def record (f : (D → A) → D → Q) (s : Finset D) (x : D → A) : Record D Q A :=
  fun i => if i ∈ s then some (f x i,x i) else none

variable [DecidableEq A]

def completions (s : Finset D) (x : D → A) := univ.filter (fun y : D → A => ∀ j ∈ s, y j = x j)

theorem mem_completions {s : Finset D} {x y : D → A} :
    y ∈ completions s x ↔ ∀ j ∈ s, y j = x j := by simp [completions]

theorem complete (x : D → A) : completions univ x = {x} := by
  ext y
  simp [mem_completions,funext_iff]

variable {time : D → ℕ} {f : (D → A) → D → Q} {s : Finset D} {i : D}

omit [Fintype D] [Fintype A] [DecidableEq A] in
theorem record_update (hc : Causal time f) (hs : Closed time s)
    (hi : i ∉ s) (x : D → A) (a : A) :
    record f (insert i s) (Function.update x i a) =
      Function.update (record f s x) i (some (f x i,a)) := by
  have he (j) (hj : j ∈ insert i s) : f (Function.update x i a) j = f x j := by
    refine hc _ _ _ fun k hk => Function.update_of_ne ?_ _ _
    rintro rfl
    rcases mem_insert.mp hj with rfl|hj
    · exact lt_irrefl _ hk
    exact hi (hs j hj _ hk)
  funext j
  by_cases hj : j = i
  · subst j
    simp [record,he i (mem_insert_self ..)]
  rw [Function.update_of_ne hj]
  by_cases hm : j ∈ s
  · simp [record,hm,he j (mem_insert_of_mem hm),Function.update_of_ne hj]
  simp [record,hm,hj]

def Allows (W : Table C) (entry : Record D Q A → C) (S : Finset (Record D Q A)) : Prop :=
  ∀ c ∈ S, ∀ i, c i = none → ∀ q,
    (∀ a, Function.update c i (some (q,a)) ∈ S) →
      W.legal (entry c) (fun a => entry (Function.update c i (some (q,a))))

theorem read (W : Table C) (entry : Record D Q A → C) (S : Finset (Record D Q A))
    (hw : Allows W entry S) (hc : Causal time f) (he : ∀ s x, record f s x ∈ S)
    (hs : Closed time s) (x : D → A) :
    W.Read (fun y => entry (record f univ y)) (entry (record f s x)) (completions s x) := by
  suffices hh : ∀ k : ℕ, Fintype.card D ≤ s.card + k →
      W.Read (fun y => entry (record f univ y)) (entry (record f s x)) (completions s x) from
    hh _ (Nat.le_add_left _ _)
  intro k
  induction k generalizing s x with
  | zero =>
    intro hk
    have hs' : s = univ := eq_univ_of_card s (le_antisymm (card_le_univ s) (by omega))
    rw [hs',complete]
    exact .done x
  | succ k ih =>
    intro hk
    by_cases hfull : s = univ
    · rw [hfull,complete]
      exact .done x
    have hn : sᶜ.Nonempty := nonempty_iff_ne_empty.mpr (mt (compl_eq_empty_iff _).mp hfull)
    obtain ⟨i,hi',hmin⟩ := exists_min_image _ time hn
    have hi := mem_compl.mp hi'
    have hnext : Closed time (insert i s) := by
      intro j hj l hl
      apply mem_insert_of_mem
      rcases mem_insert.mp hj with rfl|hm
      · exact by_contra fun hh => hl.not_ge (hmin l (mem_compl.mpr hh))
      exact hs j hm l hl
    let parts (a : A) := completions (insert i s) (Function.update x i a)
    have dis : (↑(univ : Finset A) : Set A).PairwiseDisjoint parts := by
      intro a _ b _ hab
      apply disjoint_left.mpr
      intro y ha hb
      have ha' := mem_completions.mp ha i (mem_insert_self ..)
      have hb' := mem_completions.mp hb i (mem_insert_self ..)
      exact hab (by simpa using ha'.symm.trans hb')
    have hu : completions s x = univ.biUnion parts := by
      ext y
      rw [mem_completions,mem_biUnion]
      constructor
      · intro hy
        refine ⟨y i,mem_univ _,mem_completions.mpr ?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl|hm
        · simp
        have hji : j ≠ i := by rintro rfl; contradiction
        rw [Function.update_of_ne hji,hy j hm]
      rintro ⟨a,_,ha⟩ j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      simpa only [Function.update_of_ne hji] using
        mem_completions.mp ha j (mem_insert_of_mem hj)
    have legal := hw _ (he s x) i (by simp [record,hi]) (f x i)
      (fun a => by rw [← record_update hc hs hi]; exact he _ _)
    rw [hu]
    apply Table.Read.ask legal dis
    intro a
    rw [← record_update hc hs hi]
    apply ih hnext
    rw [card_insert_of_notMem hi]
    omega

end
end IntervalSums.Comparison.Adaptive
