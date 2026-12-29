/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathDigits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A uniform tape solver for signed longest paths

The input gives the expanded layered adjacency lists with signed
rational weights in the reference format of Path.Layer. A common
edge enumeration fixes the meaning of the indices. The only initial
table is a row of zeros for the empty suffix.

One machine works for all numbers of layers and edges and all weight
widths. It either writes a zero bit for infeasibility or a one followed
by one canonical natural field per layer, in order.
-/
namespace IntervalSums.Machine.Path.Solve
open Enumerate (Input)
open SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

def drain := Batch.Loop.program (rev (single .pop))

theorem drain_run (xs ys : Tape) : Runs drain (3*xs.length) xs ys [] ys := by
  induction xs with
  | nil => exact ⟨0,Nat.zero_le _,none,rfl,rfl⟩
  | cons b xs ih =>
    obtain ⟨k,hk,h⟩ := Batch.Loop.invoke (rev (single .pop))
      (show 0 < (b :: xs).length by simp) (SumProgram.drop b ys xs).rev
    obtain ⟨j,hj,q,hg,hs⟩ := ih
    rw [List.length_cons,Nat.mul_succ]
    exact ⟨_,by omega,q,(Batch.Loop.machine _).run_append h hg,hs⟩

def absent := drain ⋄ rev drain ⋄ single (.push false)
def beginPath := push ⋄ Digits.skipField ⋄ erase ⋄ rev push
def found := beginPath ⋄ Digits.extract ⋄ single (.push true)
def decode := branch found absent

def decodeTime (s n : Nat) := Digits.extractTime s n + 3*(n*(s+1)+1) + 10*s+100

theorem absent_run {b s n : Nat} (hb : size b ≤ s) :
    Runs decode (decodeTime s n) (record none) (Digits.commands b n) [] [false] := by
  let xs := (record none).tail
  let ys := Digits.commands b n
  have ha := ((drain_run xs ys).seq (drain_run ys []).rev).seq (emit false [] [])
  have h : Runs decode _ (record none) ys [] [false] :=
    choose (p := found) (q := absent) true (n := 3*xs.length+1+3*ys.length+1+1) ha
  apply h.mono
  have := Nat.mul_le_mul_left n (Nat.add_le_add_right hb 1)
  unfold ys
  rw [Digits.length_commands,show xs.length = 13 from rfl,decodeTime]
  omega

variable {V G : Type} [DecidableEq G] [DecidableEq V]
  (src dst : G → V) (o : Input G) {n d s : Nat}

def answer (p : Fin n → G) := true :: (Digits.indices o p).flatMap field

theorem prep_run (z : Nat) (x : Rat) (ys : Tape) :
    Runs beginPath (4*size z+(ratField x).length+15)
      (cons z (cons 1 (ratField x))) ys (field z) ys := by
  have hu := (move z (cons 1 (ratField x)) ys).seq (Digits.skip_run 1 _ _)
  have he := erase_run x [] (cons z ys)
  have hp := (move z ys []).rev
  rw [List.append_nil] at he
  unfold cons at hp
  rw [List.append_nil] at hp
  apply ((hu.seq he).seq hp).mono
  rw [show size 1 = 3 from rfl]
  omega

theorem found_run (p : Fin n → G) (x : Rat) (hb : size (o.data.length+1) ≤ s)
    (h : Fits s (some (DP.pack o n p,x))) :
    Runs decode (decodeTime s n) (record (some (DP.pack o n p,x)))
      (Digits.commands (o.data.length+1) n) [] (answer o p) := by
  let z := DP.pack o n p
  have he : ratField (z : Rat) = false :: (field z ++ field 1) := by
    simp [ratField]
  obtain ⟨hz,hx⟩ := h
  change (ratField (z : Rat)).length ≤ s at hz
  change (ratField x).length ≤ s at hx
  rw [he,List.length_cons,List.length_append] at hz
  have hp : size z ≤ s := by unfold size;omega
  have hd := Digits.extract_run o p hp hb
  have hr := ((prep_run z x _).seq hd).seq (emit true _ _)
  let t := 4*size z+(ratField x).length+15 + 1 + Digits.extractTime s n + 1 + 1
  have hu := choose (p := found) (q := absent) (n := t) false hr
  rw [record,key,score,he,List.cons_append,List.append_assoc]
  apply hu.mono
  unfold t decodeTime
  omega

def source (allow : Fin n → G → Bool) (w : Fin n → G → Rat) :=
  Load.input (DP.initial o n [none]) (DP.commands src dst o n allow w [none] [])

def input (allow : Fin n → G → Bool) (w : Fin n → G → Rat) :=
  Load.input (source src dst o allow w) (Digits.commands (o.data.length+1) n)

def machine := Load.program ⋄ Keep.program Schedule.machine ⋄ decode

def inputBound (m s n : Nat) := 2*Schedule.size s m n+1+(n*(s+1)+1)

def stackTime (m s n : Nat) := 2*inputBound m s n + 1 +
  Keep.cost (Schedule.cost s m n) (Schedule.size s m n) (Schedule.total s m) + 1 +
  decodeTime s n

theorem run {m : Nat} (allow : Fin n → G → Bool) (w : Fin n → G → Rat)
    (hw : ∀ j e, Dot.width (w j e) ≤ d) (hm : o.data.length+1 ≤ m)
    (hs : DP.limit m d n ≤ s) (hb : size (o.data.length+1) ≤ s)
    (out : Tape) (hd : Runs decode (decodeTime s n)
      (record (DP.result src dst o n allow w none)) (Digits.commands (o.data.length+1) n) [] out) :
    (input src dst o allow w).length ≤ inputBound m s n ∧
    Runs machine (stackTime m s n) (input src dst o allow w) [] [] out := by
  have h := DP.trace src dst o allow w hw (by omega : o.data.length ≤ m) hs [none]
    (by rw [List.length_singleton]; omega)
  obtain ⟨hx,hr⟩ := h.finish
  have hz := h.final
  simp only [List.map_cons,List.map_nil,entries,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    at hr hz
  have hu : (input src dst o allow w).length ≤ inputBound m s n := by
    have := Nat.mul_le_mul_left n (Nat.add_le_add_right hb 1)
    rw [input,Load.length_input,Digits.length_commands,inputBound,source]
    omega
  have hv := Keep.run hr (Digits.commands (o.data.length+1) n)
  refine ⟨hu,?_⟩
  apply (((Load.run (source src dst o allow w) _).seq hv).seq hd).mono
  have := Keep.cost_mono (Nat.le_refl (Schedule.cost s m n)) hx hz
  unfold stackTime
  unfold input at hu
  unfold source at *
  omega

def outputSpec (allow : Fin (n+1) → G → Bool) (w : Fin (n+1) → G → Rat) (out : Tape) :=
  (out = [false] ∧ ∀ p, ¬ CutGraph.Longest.Valid src dst allow p) ∨
    ∃ p, out = answer o p ∧ CutGraph.Longest.Valid src dst allow p ∧
      ∀ q, CutGraph.Longest.Valid src dst allow q → (∑ j, w j (q j)) ≤ ∑ j, w j (p j)

def bits (m d n : Nat) := DP.limit m d n + 2*m+3

theorem solve (allow : Fin (n+1) → G → Bool) (w : Fin (n+1) → G → Rat)
    (hw : ∀ j e, Dot.width (w j e) ≤ d) :
    let m := o.data.length+1
    let s := bits m d (n+1)
    let xs := input src dst o allow w
    xs.length ≤ inputBound m s (n+1) ∧
      ∃ out, Runs machine (stackTime m s (n+1)) xs [] [] out ∧ outputSpec src dst o allow w out := by
  intro m s xs
  have hs : DP.limit m d (n+1) ≤ s := by unfold s bits;omega
  have hb : size m ≤ s := by
    have := digits_le (n := m) (b := m+1) (by omega) ((Nat.lt_succ_self m).trans Nat.lt_two_pow_self)
    rw [size,length_field]
    unfold s bits
    omega
  have h := run src dst o allow w hw (Nat.le_refl m) hs hb
  have hi := DP.dominates src dst o allow w none
  cases e : DP.result src dst o (n+1) allow w none with
  | none =>
    rw [e] at h hi
    obtain ⟨hx,hr⟩ := h _ (absent_run hb)
    refine ⟨hx,_,hr,Or.inl ⟨rfl,?_⟩⟩
    intro p hp
    obtain ⟨_,_,he,_⟩ := hi p ((DP.legal_iff _ _ _ _ _).mpr ⟨rfl,hp⟩)
    contradiction
  | some a =>
    obtain ⟨z,x⟩ := a
    have hf := DP.small_fits (DP.result_width src dst o allow w hw
      (show o.data.length ≤ m by omega) none) hs
    rw [e] at hf h hi
    obtain ⟨p,hp,rfl,rfl⟩ := DP.sound src dst o allow w none e
    obtain ⟨hx,hr⟩ := h _ (found_run o p _ hb hf)
    refine ⟨hx,_,hr,Or.inr ⟨p,rfl,((DP.legal_iff _ _ _ _ _).mp hp).2,?_⟩⟩
    intro q hq
    obtain ⟨_,_,he,hv⟩ := hi q ((DP.legal_iff _ _ _ _ _).mpr ⟨rfl,hq⟩)
    cases he
    exact hv

def time (m d n : Nat) := 2*stackTime m (bits m d n) n
def lengthBound (m d n : Nat) := inputBound m (bits m d n) n

open Multitape in
def Computes (t : Nat) (xs out : Tape) :=
  let tm := compile machine.machine
  let init := setup (machine.start,streams xs [])
  ∃ k ≤ t, ∃ q, tm.Halts k init (setup (q,streams [] out)) ∧
    ∀ j ≤ k, ∀ z, tm.run j init = some z → space z.2 ≤ xs.length + 4*t + 4

open Multitape in
theorem realize {t : Nat} {xs out : Tape} (h : Runs machine t xs [] [] out) :
    Computes (2*t) xs out := by
  obtain ⟨k,hk,q,hr⟩ := h.tapes
  refine ⟨k,hk,q,hr,?_⟩
  intro j hj z hz
  have hs := (compile machine.machine).run_space hz
  simp only [setup, streams, space, layout, span_strip, List.length_nil] at hs
  unfold space
  omega

/-- All input and running time bounds depend only on the edge count,
number of layers and a width bound for the individual rational rewards. -/
theorem tapes (allow : Fin (n+1) → G → Bool) (w : Fin (n+1) → G → Rat)
    (hw : ∀ j e, Dot.width (w j e) ≤ d) :
    let m := o.data.length+1
    let xs := input src dst o allow w
    xs.length ≤ lengthBound m d (n+1) ∧
      ∃ out, Computes (time m d (n+1)) xs out ∧ outputSpec src dst o allow w out := by
  obtain ⟨hl,out,hr,ho⟩ := solve src dst o allow w hw
  exact ⟨hl,out,realize hr,ho⟩

theorem answer_injective {p q : Fin n → G} (h : answer o p = answer o q) : p = q := by
  have inj (xs ys : List Nat) (he : xs.flatMap field = ys.flatMap field) : xs = ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons a ys =>
        have hh := congrArg List.length he
        simp at hh
        omega
    | cons a xs ih =>
      cases ys with
      | nil =>
        have hh := congrArg List.length he
        simp at hh
      | cons b ys =>
        rw [List.flatMap_cons,List.flatMap_cons] at he
        have hh := congrArg readField he
        rw [read_field,read_field] at hh
        obtain ⟨rfl,e⟩ := Prod.mk.inj hh
        exact congrArg (a :: ·) (ih _ e)
  have he := inj _ _ (List.cons.inj h).2
  funext j
  have hu := congrArg (fun xs => xs[j.val]?) he
  simp only [Digits.indices,List.getElem?_ofFn,j.isLt,↓reduceDIte,Fin.eta,Option.some.injEq] at hu
  have hv := List.getElem?_idxOf (o.complete (p j))
  rw [hu,List.getElem?_idxOf (o.complete (q j))] at hv
  exact (Option.some.inj hv).symm

end IntervalSums.Machine.Path.Solve
