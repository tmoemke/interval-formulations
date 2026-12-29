/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathOps
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One relaxation with a signed score and a path witness

A table cell has two canonical rational fields. The first is a nonnegative
path code, or −1 for an absent continuation. The second is the score.
For a reachable suffix, prepending edge i replaces the witness z by
z * B + i. The separate reachability test allows arbitrary negative scores.
-/
namespace IntervalSums.Machine.Path
open SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

abbrev Cell := Option (Nat × Rat)

def key : Cell → Rat
  | none => -1
  | some (z,_) => z

def score : Cell → Rat
  | none => 0
  | some (_,x) => x

def memory (a : Cell) (ys : Tape) := ratField (score a) ++ (ratField (key a) ++ ys)
def record (a : Cell) := ratField (key a) ++ ratField (score a)

theorem neg_key (a : Cell) : decide ((key a).num < 0) = a.isNone := by
  cases a with
  | none => rfl
  | some a =>
    simp only [key,Rat.num_natCast,Option.isNone_some,decide_eq_false_iff_not]
    omega

structure Term where
  tail : Cell
  radix : Nat
  choice : Nat
  weight : Rat

def Term.result (t : Term) : Cell :=
  t.tail.map fun a => (a.1*t.radix+t.choice,t.weight+a.2)

def keep (a b : Cell) : Cell :=
  if b.isNone then a else if score b < score a ∧ a.isSome then a else b

def step (a : Cell) (t : Term) := keep a t.result

def payload (t : Term) (xs : Tape) :=
  ratField (key t.tail) ++ (ratField t.radix ++ (ratField t.choice ++
    (ratField t.weight ++ (ratField (score t.tail) ++ xs))))

def fields (t : Term) (xs : Tape) :=
  ratField (key t.tail) ++ (ratField t.weight ++ (ratField (score t.tail) ++ payload t xs))

def Fits (s : Nat) (a : Cell) : Prop :=
  (ratField (key a)).length ≤ s ∧ (ratField (score a)).length ≤ s

def Term.FitsIn (t : Term) (s : Nat) : Prop :=
  Fits s t.tail ∧ (ratField (t.radix : Rat)).length ≤ s ∧
  (ratField (t.choice : Rat)).length ≤ s ∧ (ratField t.weight).length ≤ s

def inspect (p q : Prog) :=
  branch (rev (single (.push false)) ⋄ p) (rev (single (.push true)) ⋄ q)

theorem inspect_run {p q : Prog} {n : Nat} {xs ys u v : Tape} {a : Rat}
    (h : Runs (if decide (a.num < 0) then q else p) n (ratField a ++ xs) ys u v) :
    Runs (inspect p q) (n+3) (ratField a ++ xs) ys u v := by
  let b := decide (a.num < 0)
  rw [ratField,List.cons_append] at h ⊢
  let zs := field a.num.natAbs ++ field a.den ++ xs
  have he := (emit b ys zs).rev.seq h
  have e : (rev (single (.push b)) ⋄ (if decide (a.num < 0) then q else p)) =
      (if b then rev (single (.push true)) ⋄ q else rev (single (.push false)) ⋄ p) := by
    change (rev (single (.push b)) ⋄ (if b then q else p)) = _
    cases b <;> rfl
  rw [e] at he
  exact (choose b he).mono (by omega)

def lose := erase ⋄ erase ⋄ erase ⋄ erase ⋄ erase

theorem lose_run {s : Nat} (t : Term) (xs ys : Tape) (ht : t.FitsIn s) :
    Runs lose (5*s+19) (payload t xs) ys xs ys := by
  let v := ratField t.choice ++ (ratField t.weight ++ (ratField (score t.tail) ++ xs))
  have hu := (erase_run (key t.tail) _ ys).seq (erase_run (t.radix : Rat) v ys)
  have hv := (hu.seq (erase_run (t.choice : Rat) _ ys)).seq (erase_run t.weight _ ys)
  apply (hv.seq (erase_run (score t.tail) xs ys)).mono
  obtain ⟨⟨_,_⟩,_,_,_⟩ := ht
  omega

def win := rev erase ⋄ rev erase ⋄ Canonical.program .mul ⋄ rev Canonical.copy ⋄
  Canonical.program .add ⋄ Canonical.program .add

theorem win_run {s : Nat} (t : Term) (a : Cell) (xs ys : Tape) (ha : Fits s a)
    (ht : t.FitsIn s) (h : t.tail.isNone = false) :
    Runs win (5 * arithTime s) (payload t xs) (memory a ys) xs (memory t.result ys) := by
  let x := key t.tail
  let b : Rat := t.radix
  let i : Rat := t.choice
  let z := score t.tail
  let r := ratField t.weight ++ (ratField z ++ xs)
  let v := ratField i ++ r
  have he : key t.result = x*b+i ∧ score t.result = t.weight+z := by
    unfold x b i z Term.result
    cases ht : t.tail with
    | none => rw [ht] at h; contradiction
    | some a => simp [key,score]
  have h₀ := (erase_run (score a) (ratField (key a) ++ ys) (payload t xs)).rev.seq
    (erase_run (key a) ys (payload t xs)).rev
  have hm := Canonical.run .mul x b v ys
  have hi := Canonical.run .add (x*b) i r ys
  have hs := Canonical.run .add t.weight z xs (ratField (x*b+i) ++ ys)
  simp only [List.append_assoc,List.length_append,Canonical.eval] at hm hi hs
  unfold memory
  rw [he.1,he.2]
  apply ((((h₀.seq hm).seq (Canonical.copy_run (x*b) ys v).rev).seq hi).seq hs).mono
  obtain ⟨⟨hx,hz⟩,hb,hi,hw⟩ := ht
  obtain ⟨h₁,h₂⟩ := ha
  change (ratField x).length ≤ s at hx
  change (ratField z).length ≤ s at hz
  change (ratField b).length ≤ s at hb
  change (ratField i).length ≤ s at hi
  have hu := Dot.encoded_upper (x*b)
  have hv := Dot.width_mul x b
  have := Dot.encoded_lower x
  have := Dot.encoded_lower b
  have := Canonical.stackTime_mono .mul
    (show (ratField x).length + (ratField b).length ≤ 12*s+9 by omega)
  have := Canonical.stackTime_mono .add
    (show (ratField (x*b)).length + (ratField i).length ≤ 12*s+9 by omega)
  have := Canonical.stackTime_mono .add
    (show (ratField t.weight).length + (ratField z).length ≤ 12*s+9 by omega)
  unfold arithTime
  omega

/-- A lower-scoring candidate wins precisely if there is no incumbent. -/
def rescue := rev Canonical.copy ⋄ rev (inspect
  (rev (Canonical.copy ⋄ lose)) (rev (Canonical.copy ⋄ win)))

theorem rescue_run {s : Nat} (t : Term) (a : Cell) (xs ys : Tape) (ha : Fits s a)
    (ht : t.FitsIn s) (h : t.tail.isNone = false) :
    Runs rescue (6 * arithTime s) (payload t xs) (memory a ys) xs
      (memory (if a.isNone then t.result else a) ys) := by
  let v := ratField (key a) ++ ys
  have hc := Canonical.copy_run (score a) (payload t xs) v
  have he : Runs (if decide ((key a).num < 0) then rev (Canonical.copy ⋄ win)
      else rev (Canonical.copy ⋄ lose)) (2*s+4+5*arithTime s)
      (ratField (key a) ++ ys) (ratField (score a) ++ payload t xs)
      (memory (if a.isNone then t.result else a) ys) xs := by
    rw [neg_key]
    cases e : a.isNone
    · apply (hc.seq (lose_run t xs (memory a ys) ht)).rev.mono
      have := ha.2
      unfold arithTime
      omega
    · apply (hc.seq (win_run t a xs ys ha ht h)).rev.mono
      have := ha.2
      omega
  apply ((Canonical.copy_run (score a) v (payload t xs)).rev.seq (inspect_run he).rev).mono
  have := ha.2
  unfold arithTime
  omega

def relax := test ⋄ branch win rescue

theorem relax_run {s : Nat} (t : Term) (a : Cell) (xs ys : Tape) (ha : Fits s a)
    (ht : t.FitsIn s) (h : t.tail.isNone = false) :
    Runs relax (8*arithTime s)
      (ratField t.weight ++ (ratField (score t.tail) ++ payload t xs)) (memory a ys)
      xs (memory (step a t) ys) := by
  have h₀ := test_run (score a) t.weight (score t.tail) (payload t xs) (ratField (key a) ++ ys)
    ha.2 ht.2.2.2 ht.1.2
  have hb : Runs (if decide (t.weight + score t.tail < score a) then rescue else win)
      (6*arithTime s) (payload t xs) (memory a ys) xs (memory (step a t) ys) := by
    have hu : t.result.isNone = false ∧ score t.result = t.weight + score t.tail := by
      unfold Term.result
      cases et : t.tail with
      | none => rw [et] at h; contradiction
      | some x => exact ⟨rfl,rfl⟩
    rw [step, keep, hu.1, hu.2]
    by_cases e : t.weight + score t.tail < score a
    · simp only [e,true_and,decide_true,↓reduceIte,Bool.false_eq_true]
      rw [show (if a.isSome then a else t.result) = (if a.isNone then t.result else a) from
          by cases a <;> rfl]
      exact rescue_run t a xs ys ha ht h
    · simp only [e,false_and,decide_false,↓reduceIte,Bool.false_eq_true]
      exact (win_run t a xs ys ha ht h).mono (by omega)
  apply (h₀.seq (choose _ hb)).mono
  unfold arithTime
  omega

def discard := erase ⋄ erase ⋄ erase ⋄ lose
def update := inspect (erase ⋄ relax) discard
def stepTime (s : Nat) := 9 * arithTime s

theorem update_run {s : Nat} (t : Term) (a : Cell) (xs ys : Tape) (ha : Fits s a)
    (ht : t.FitsIn s) :
    Runs update (stepTime s) (fields t xs) (memory a ys) xs (memory (step a t) ys) := by
  let v := ratField t.weight ++ (ratField (score t.tail) ++ payload t xs)
  have he := erase_run (key t.tail) v (memory a ys)
  have hb : Runs (if decide ((key t.tail).num < 0) then discard else erase ⋄ relax)
      (s+4+8*arithTime s) (ratField (key t.tail) ++ v) (memory a ys) xs (memory (step a t) ys) := by
    rw [neg_key]
    cases h : t.tail.isNone with
    | false =>
      apply (he.seq (relax_run t a xs ys ha ht h)).mono
      have := ht.1.1
      omega
    | true =>
      have hres : t.result = none := by
        unfold Term.result
        rw [Option.isNone_iff_eq_none.mp h]
        rfl
      rw [step,keep,hres]
      apply (((he.seq (erase_run t.weight _ _)).seq (erase_run (score t.tail) _ _)).seq
        (lose_run t xs (memory a ys) ht)).mono
      obtain ⟨⟨_,_⟩,_,_,_⟩ := ht
      unfold arithTime
      omega
  apply (inspect_run hb).mono
  unfold stepTime arithTime
  omega

end IntervalSums.Machine.Path
