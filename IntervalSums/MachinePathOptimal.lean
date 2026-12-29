/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathDP
public import IntervalSums.CutLongest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact scores, path witnesses and infeasibility

The decoded digit in position j is the index of the edge used at
layer j. Soundness and domination are proved for every suffix, with
an arbitrary preceding edge. All inequalities are non-strict, so
the proof makes no assumption on the way ties are broken.
-/
namespace IntervalSums.Machine.Path.DP
open Enumerate (Input)
open CutGraph Layer

def Covers (a b : Cell) :=
  ∀ z x, b = some (z,x) → ∃ i y, a = some (i,y) ∧ x ≤ y

theorem covers_refl (a : Cell) : Covers a a := fun z x he => ⟨z,x,he,le_rfl⟩

theorem Covers.trans {a b c : Cell} (ha : Covers a b) (hb : Covers b c) : Covers a c := by
  intro z x h
  obtain ⟨i,y,h₁,h₂⟩ := hb z x h
  obtain ⟨j,r,h₃,h₄⟩ := ha i y h₁
  exact ⟨j,r,h₃,h₂.trans h₄⟩

theorem keep_covers (a b : Cell) : Covers (keep a b) a ∧ Covers (keep a b) b := by
  cases b with
  | none => exact ⟨covers_refl _,fun _ _ h => by contradiction⟩
  | some b =>
    cases a with
    | none =>
      rw [show keep none (some b) = some b by simp [keep]]
      exact ⟨fun _ _ h => by contradiction,covers_refl _⟩
    | some a =>
      simp only [keep,Option.isNone_some,Option.isSome_some,score,Bool.false_eq_true,↓reduceIte,
        and_true]
      split
      · next h =>
        refine ⟨covers_refl _,?_⟩
        intro z x he
        cases he
        exact ⟨_,_,rfl,h.le⟩
      · next h =>
        refine ⟨?_,covers_refl _⟩
        intro z x he
        cases he
        exact ⟨_,_,rfl,le_of_not_gt h⟩

theorem fold_covers (ts : List Term) (a : Cell) :
    Covers (ts.foldl step a) a ∧ ∀ t ∈ ts, Covers (ts.foldl step a) t.result := by
  induction ts generalizing a with
  | nil => exact ⟨covers_refl _,fun _ h => by contradiction⟩
  | cons t ts ih =>
    obtain ⟨h₁,h₂⟩ := ih (step a t)
    obtain ⟨h₃,h₄⟩ := keep_covers a t.result
    refine ⟨h₁.trans h₃,fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h₁.trans h₄
    · exact h₂ _ hu

theorem fold_mem (ts : List Term) (a : Cell) :
    ts.foldl step a = a ∨ ∃ t ∈ ts, ts.foldl step a = t.result := by
  induction ts generalizing a with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
    rw [List.foldl_cons]
    rcases ih (step a t) with e | ⟨u,hu,he⟩
    · rw [e]
      have h : step a t = a ∨ step a t = t.result := by
        unfold step keep
        split
        · exact Or.inl rfl
        · split <;> simp
      exact h.imp_right fun he => ⟨t,List.mem_cons_self,he⟩
    · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,he⟩

variable {V G : Type} [DecidableEq G] [DecidableEq V]
  (src dst : G → V) (o : Input G) {n : Nat}

def Legal : (k : Nat) → (Fin k → G → Bool) → Option G → (Fin k → G) → Prop
  | 0,_,_,_ => True
  | k+1,allow,a,p =>
    allow 0 (p 0) = true ∧ follows src dst a (p 0) = true ∧
      Legal k (fun j => allow j.succ) (some (p 0)) (fun j => p j.succ)

def pack : (k : Nat) → (Fin k → G) → Nat
  | 0,_ => 0
  | k+1,p => pack k (fun j => p j.succ) * (o.data.length+1) + o.data.idxOf (p 0)

def edgeAt (o : Input G) : Nat → Nat → Option G
  | 0,z => o.data[z % (o.data.length+1)]?
  | j+1,z => edgeAt o j (z / (o.data.length+1))

theorem edgeAt_pack (p : Fin n → G) (j : Fin n) : edgeAt o j.val (pack o n p) = some (p j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let z := pack o n (fun i => p i.succ)
    let m := o.data.length+1
    let a := o.data.idxOf (p 0)
    have h : a < m := Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr (o.complete _))
    rw [pack]
    cases j using Fin.cases with
    | zero =>
      have e : (z*m+a)%m = a := by
        rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
      rw [Fin.val_zero,edgeAt,e]
      exact List.getElem?_idxOf (o.complete _)
    | succ i =>
      have e : (z*m+a)/m = z := by
        rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]
      rw [Fin.val_succ,edgeAt,e]
      exact ih _ i

omit [DecidableEq G] in
theorem legal_iff (allow : Fin (n+1) → G → Bool) (a : Option G) (p : Fin (n+1) → G) :
    Legal src dst (n+1) allow a p ↔
      follows src dst a (p 0) = true ∧ Longest.Valid src dst allow p := by
  induction n generalizing a with
  | zero =>
    rw [Legal,Legal]
    refine ⟨fun h => ⟨h.2.1,fun j => ?_,fun i => Fin.elim0 i⟩,
      fun h => ⟨h.2.1 _,h.1,trivial⟩⟩
    rw [show j = 0 by omega]
    exact h.1
  | succ n ih =>
    rw [Legal,ih,follows,decide_eq_true_iff]
    refine ⟨fun h => ⟨h.2.1,?_⟩,fun h => ⟨h.2.1 _,h.1,h.2.2 0,Longest.tail_valid _ _ h.2⟩⟩
    have hu := Longest.cons_valid src dst h.1 h.2.2.1 h.2.2.2
    have eq : Fin.cons (p 0) (fun j => p j.succ) = p := by
      funext i
      cases i using Fin.cases <;> simp
    rw [eq] at hu
    exact hu

theorem sound (allow : Fin n → G → Bool) (w : Fin n → G → Rat) (a : Option G)
    {z : Nat} {x : Rat} (h : result src dst o n allow w a = some (z,x)) :
    ∃ p, Legal src dst n allow a p ∧ z = pack o n p ∧ x = ∑ j, w j (p j) := by
  induction n generalizing a z x with
  | zero =>
    rw [result] at h
    cases h
    exact ⟨Fin.elim0,trivial,rfl,by simp⟩
  | succ n ih =>
    let f := fun e => result src dst o n (fun j => allow j.succ) (fun j => w j.succ) (some e)
    let es := choices src dst o (allow 0) a
    change best (es.map (atEdge o (w 0) f)) = some (z,x) at h
    obtain hh | ⟨t,ht,he⟩ := fold_mem (es.map (atEdge o (w 0) f)) none
    · cases h.symm.trans hh
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp ht
    obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp he').2
    have hu : (atEdge o (w 0) f e).result = some (z,x) := he.symm.trans h
    obtain ⟨⟨b,y⟩,hb,hx⟩ := Option.map_eq_some_iff.mp hu
    cases hx
    obtain ⟨p,hp,rfl,rfl⟩ := ih _ _ _ hb
    refine ⟨Fin.cons e p,?_,?_,?_⟩
    · simp only [Legal,Fin.cons_zero,Fin.cons_succ]
      exact ⟨ha,hc,hp⟩
    · simp only [pack,Fin.cons_zero,Fin.cons_succ,atEdge]
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,atEdge]

theorem dominates (allow : Fin n → G → Bool) (w : Fin n → G → Rat) (a : Option G)
    (p : Fin n → G) (hp : Legal src dst n allow a p) :
    ∃ z x, result src dst o n allow w a = some (z,x) ∧ (∑ j, w j (p j)) ≤ x := by
  induction n generalizing a with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ n ih =>
    let f := fun e => result src dst o n (fun j => allow j.succ) (fun j => w j.succ) (some e)
    let es := choices src dst o (allow 0) a
    rw [Legal] at hp
    obtain ⟨b,y,hb,hy⟩ := ih _ (fun j => w j.succ) _ _ hp.2.2
    let t := atEdge o (w 0) f (p 0)
    have ht : t ∈ es.map (atEdge o (w 0) f) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨o.complete _,Bool.and_eq_true_iff.mpr ⟨hp.1,hp.2.1⟩⟩)
    have he : t.result = some (b*t.radix+t.choice,w 0 (p 0)+y) := by
      change f (p 0) = _ at hb
      exact Option.map_eq_some_iff.mpr ⟨_,hb,rfl⟩
    obtain ⟨i,x,hx,hval⟩ := (fold_covers _ none).2 _ ht _ _ he
    rw [Fin.sum_univ_succ]
    exact ⟨_,_,hx,(add_le_add le_rfl hy).trans hval⟩

end IntervalSums.Machine.Path.DP
