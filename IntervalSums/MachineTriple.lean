/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A sum of triple products on four tapes

A binary production contributes its coefficient and two child values.
The machine multiplies the first two fields, multiplies their result by
the third, and adds the result to the accumulator. The loop control is
the same as for ordinary dot products. The operand stream includes no
precomputed child products.
-/
namespace IntervalSums.Machine.Triple
open Fields Multitape SumProgram
open Dot (width width_mul width_add encoded_lower encoded_upper)
local infixl:60 " ⋄ " => SumProgram.seq

abbrev Term := Rat × Rat × Rat

def pack (p : Term) := (ratField p.1 ++ ratField p.2.1) ++ ratField p.2.2
def body (ts : List Term) := ts.flatMap pack
def input (ts : List Term) := unary ts.length ++ body ts
def pair (p : Term) : Dot.Pair := (p.1 * p.2.1,p.2.2)
def total (ts : List Term) := Dot.dot (ts.map pair)

theorem input_codec (ts : List Term) :
    input ts = (Codec.rat.prod (Codec.rat.prod Codec.rat)).list.encode ts := by
  change _ = unary ts.length ++ ts.flatMap (fun p => ratField p.1 ++
    (ratField p.2.1 ++ ratField p.2.2))
  unfold input body pack
  simp only [List.append_assoc]

def update := Canonical.copy ⋄ Canonical.program .mul ⋄ rev Canonical.copy ⋄
  Canonical.program .mul ⋄ rev (Canonical.program .add)

def cost (s : Nat) :=
  16*s + 22 + Canonical.stackTime .mul s + Canonical.stackTime .mul (4*s+6) +
    Canonical.stackTime .add (4*s+6)

def step (a : Rat) (p : Term) := p.1*p.2.1*p.2.2 + a

theorem update_spec (s : Nat) (a x y z : Rat) (xs ys : Tape)
    (h : width a + (pack (x,y,z)).length ≤ s) :
    width (x*y*z+a) ≤ width a + (pack (x,y,z)).length ∧
    Runs update (cost s) (ratField a ++ (pack (x,y,z) ++ xs)) ys
      (ratField (x*y*z+a) ++ xs) ys := by
  have ha := encoded_upper a
  have hxy := encoded_upper (x*y)
  have hxyz := encoded_upper (x*y*z)
  have hp := width_mul x y
  have hp' := width_mul (x*y) z
  have hx := encoded_lower x
  have hy := encoded_lower y
  have hz := encoded_lower z
  simp only [pack,List.length_append] at h ⊢
  constructor
  · have := width_add (x*y*z) a
    omega
  have hm := Canonical.stackTime_mono .mul
    (show (ratField x ++ ratField y).length ≤ s by rw [List.length_append]; omega)
  have hm' := Canonical.stackTime_mono .mul
    (show (ratField (x*y) ++ ratField z).length ≤ 4*s+6 by rw [List.length_append]; omega)
  have hs := Canonical.stackTime_mono .add
    (show (ratField (x*y*z) ++ ratField a).length ≤ 4*s+6 by rw [List.length_append]; omega)
  have g₁ := Canonical.copy_run a ((ratField x ++ ratField y) ++ (ratField z ++ xs)) ys
  have g₂ := Canonical.run .mul x y (ratField z ++ xs) (ratField a ++ ys)
  have g₃ := (Canonical.copy_run (x*y) (ratField a ++ ys) (ratField z ++ xs)).rev
  have g₄ := Canonical.run .mul (x*y) z xs (ratField a ++ ys)
  have g₅ := (Canonical.run .add (x*y*z) a ys xs).rev
  rw [List.append_assoc] at g₄ g₅
  rw [List.append_assoc (ratField x ++ ratField y)]
  exact ((((g₁.seq g₂).seq g₃).seq g₄).seq g₅).mono (by unfold cost; omega)

def machine := Dot.Loop.machine update
def initial (x y : Tape) := Dot.Loop.clean (Q := update.State) .start x y
def final (x y : Tape) := Dot.Loop.clean (Q := update.State) (.output .done) x y
def time (s : Nat) := 2 * Dot.Loop.stackTime cost s

theorem fold_eq (ts : List Term) (a : Rat) :
    ts.foldl step a = total ts + a := by
  have h : ts.foldl step a = (ts.map pair).foldl Dot.step a := by
    induction ts generalizing a with
    | nil => rfl
    | cons t ts ih => exact ih (step a t)
  exact h.trans (Dot.fold_eq _ _)

theorem iterations (s : Nat) (a : Rat) (ts : List Term)
    (xs ys : Tape) (hw : width a + (body ts).length ≤ s) :
    ∃ k ≤ ts.length * (cost s + 2) + (8*s+10), machine.Halts k
      (Dot.Loop.clean .again (ratField a ++ (body ts ++ xs)) (unary ts.length ++ ys))
      (final xs (ratField (ts.foldl step a) ++ ys)) := by
  induction ts generalizing a with
  | nil =>
    have ha := encoded_upper a
    refine ⟨_, ?_, Dot.Loop.finish update a xs ys⟩
    simp only [List.length_nil, Nat.zero_mul]
    omega
  | cons t ts ih =>
    obtain ⟨x,y,z⟩ := t
    have e : body ((x,y,z)::ts) = pack (x,y,z) ++ body ts := rfl
    rw [e, List.length_append] at hw
    obtain ⟨hwidth, hcall⟩ := update_spec s a x y z (body ts ++ xs) (unary ts.length ++ ys)
      (by omega)
    obtain ⟨t, ht, h₁⟩ := Dot.Loop.invoke update hcall
    obtain ⟨u, hu, h₂, hs⟩ := ih (x*y*z+a) (by omega)
    rw [e, List.append_assoc (pack (x,y,z)), List.length_cons,
      show unary (ts.length+1) = true :: unary ts.length by
        simp [unary, List.replicate_succ], List.cons_append, List.foldl_cons, Nat.succ_mul]
    exact ⟨_, by omega, machine.run_append h₁ h₂, hs⟩

theorem run (ts : List Term) (xs ys : Tape) :
    ∃ n ≤ Dot.Loop.stackTime cost (input ts).length, machine.Halts n
      (initial (input ts ++ xs) ys) (final xs (ratField (total ts) ++ ys)) := by
  let s := (input ts).length
  have he : s = ts.length + 1 + (body ts).length := by
    unfold s input
    rw [List.length_append,length_unary]
  have h₀ := Dot.Loop.prepare update ts.length (body ts ++ xs) ys
  obtain ⟨k, hk, h₁, hf⟩ := iterations s 0 ts xs ys (by rw [Dot.width_zero]; omega)
  rw [fold_eq,Rat.add_zero] at h₁ hf
  have hc := Nat.mul_le_mul_right (cost s + 2) (show ts.length ≤ s by omega)
  rw [input, List.append_assoc]
  refine ⟨_, ?_, machine.run_append h₀ h₁, hf⟩
  change _ ≤ s*(cost s+2) + 9*s + 19
  omega

theorem time_mono {l k : Nat} (h : l ≤ k) : time l ≤ time k := by
  have hm := Canonical.stackTime_mono .mul h
  have hm' := Canonical.stackTime_mono .mul (show 4*l+6 ≤ 4*k+6 by omega)
  have ha := Canonical.stackTime_mono .add (show 4*l+6 ≤ 4*k+6 by omega)
  have hc : cost l ≤ cost k := by unfold cost; omega
  have hp := Nat.mul_le_mul h (Nat.add_le_add_right hc 2)
  unfold time Dot.Loop.stackTime
  omega

def Computes (ts : List Term) (result : Rat) (l : Nat) : Prop :=
  let tm := compile machine
  let src := setup (initial (input ts) [])
  (input ts).length ≤ l ∧
  ∃ n ≤ time l, tm.Halts n src (setup (final [] (ratField result))) ∧
    ∀ k ≤ n, ∀ z, tm.run k src = some z → space z.2 ≤ l + 4*time l + 4

theorem computes {ts : List Term} {r : Rat} {l : Nat}
    (hv : total ts = r) (hl : (input ts).length ≤ l) : Computes ts r l := by
  subst r
  obtain ⟨n,hn,h⟩ := run ts [] []
  rw [List.append_nil, List.append_nil] at h
  have ht := Nat.le_trans (Nat.mul_le_mul_left 2 hn) (time_mono hl)
  refine ⟨hl,_,ht,simulate _ h,?_⟩
  intro k hk z hz
  have hs := (compile machine).run_space hz
  simp only [initial, Dot.Loop.clean, streams, setup, space, layout, span_strip,
    List.length_nil] at hs
  unfold space
  omega

end IntervalSums.Machine.Triple
