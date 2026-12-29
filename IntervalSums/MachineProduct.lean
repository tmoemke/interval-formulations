/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSwap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Multiplication of signed rational fields

First form the product of the denominators, then the product of the
unsigned numerators. The sign is the exclusive or of the input signs.
Both products are canonical natural fields. The resulting fraction can
have common factors and a negative zero. The machine returns this unreduced
fraction. The reader theorem identifies its exact rational value without
charging the machine for a reduction that it never performs.
-/
namespace IntervalSums.Machine.Product
open Fields Multitape

def sign (x : Rat) := decide (x.num < 0)

def result (x y : Rat) : Tape :=
  (sign x ^^ sign y) :: (field (x.num.natAbs * y.num.natAbs) ++ field (x.den * y.den))

private theorem signed (x : Rat) :
    (if sign x then -Int.ofNat x.num.natAbs else Int.ofNat x.num.natAbs) = x.num := by
  by_cases h : x.num < 0
  · simp [sign, h, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)]
  · simp [sign, h, Int.ofNat_natAbs_of_nonneg (Int.le_of_not_gt h)]

private theorem xor_mul (a b : Nat) (s t : Bool) :
    (if s ^^ t then -Int.ofNat (a*b) else Int.ofNat (a*b)) =
      (if s then -Int.ofNat a else Int.ofNat a) * (if t then -Int.ofNat b else Int.ofNat b) := by
  change (if s ^^ t then -((a*b : Nat) : Int) else ((a*b : Nat) : Int)) = _
  rw [Int.natCast_mul]
  cases s <;> cases t <;> simp [Int.neg_mul, Int.mul_neg]

theorem read_result (x y : Rat) (ys : Tape) : readRat (result x y ++ ys) = (x*y, ys) := by
  simp only [result, List.cons_append, List.append_assoc, readRat, List.tail_cons,
    List.headD_cons, read_field, xor_mul, signed, Int.natCast_mul, ← Rat.divInt_mul_divInt,
    Rat.num_divInt_den]

inductive State where
  | start
  | saveA (s : Bool) (q : Fields.Phase)
  | saveB (s : Bool) (q : Fields.Phase)
  | signB (s : Bool)
  | orderB (s : Bool) (q : Swap.State)
  | loadB (s : Bool) (q : Fields.Phase)
  | mulB (s : Bool) (q : Apply.State)
  | orderA (s : Bool) (q : Swap.State)
  | loadA (s : Bool) (q : Fields.Phase)
  | mulA (s : Bool) (q : Apply.State)
  | emit (s : Bool)
  | done
  deriving DecidableEq, Repr

open State
variable {Q : Type}

def group (p : Control Q) (f : Bool → Q → State) :=
  p.states.map (f false) ++ p.states.map (f true)

theorem mem_group (p : Control Q) (f : Bool → Q → State) (s : Bool) (q : Q) :
    f s q ∈ group p f := by
  cases s
  · exact List.mem_append_left _ (List.mem_map_of_mem (p.complete q))
  · exact List.mem_append_right _ (List.mem_map_of_mem (p.complete q))

def call (p : Control Q) (f : Q → State) (q : Q) (h : Four Cell) (next : State) :=
  match p.instruction q h with
  | some (q',a) => some (f q',a)
  | none => some (next,Arithmetic.idle)

def cp := fields Fields.copy
def back := flipped cp
def rev := flipped Swap.machine
def mul := Apply.machine .mul

def machine : Control State where
  enumerate _ := [start,signB true,signB false,emit true,emit false,done] ++
    group cp saveA ++ group cp saveB ++ group Swap.machine orderB ++ group back loadB ++
    group mul mulB ++ group rev orderA ++ group back loadA ++ group mul mulA
  complete v := by
    cases v with
    | start | done =>
      repeat apply List.mem_append_left
      decide
    | signB s | emit s =>
      repeat apply List.mem_append_left
      cases s <;> decide
    | saveA s q | saveB s q | orderB s q | loadB s q | mulB s q | orderA s q | loadA s q | mulA s q =>
      repeat first | exact List.mem_append_right _ (mem_group _ _ s q)
                   | apply List.mem_append_left
  instruction q h :=
    match q with
    | .start => h.src.map fun s => (saveA s (.header false),⟨.pop,.stay,.stay,.stay⟩)
    | .saveA s v => call cp (saveA s) v h (saveB s (.header false))
    | .saveB s v => call cp (saveB s) v h (signB s)
    | .signB s => h.src.map fun t => (orderB (s ^^ t) .headA,⟨.pop,.stay,.stay,.stay⟩)
    | .orderB s v => call Swap.machine (orderB s) v h (loadB s (.header false))
    | .loadB s v => call back (loadB s) v h (mulB s (.header true))
    | .mulB s v => call mul (mulB s) v h (orderA s .headA)
    | .orderA s v => call rev (orderA s) v h (loadA s (.header false))
    | .loadA s v => call back (loadA s) v h (mulA s (.header true))
    | .mulA s v => call mul (mulA s) v h (emit s)
    | .emit s => some (done,⟨.stay,.stay,.stay,.push s⟩)
    | .done => none

theorem invoke (p : Control Q) (f : Q → State) (next : State)
    (e : ∀ q h, machine.instruction (f q) h = call p f q h next)
    {t : Nat} {q v : Q} {x y : Four Tape} (h : p.Halts t (q,x) (v,y)) :
    machine.run (t+1) (f q,x) = some (next,y) := by
  have hc : machine.run t (f q,x) = some (f v,y) := by
    refine Control.lift_run p machine f ?_ h.1
    intro a b c d he
    rw [e,call,he]
  have hs := h.2
  change (p.instruction v (heads y)).map (fun i => (i.1,applyOps i.2 y)) = none at hs
  rw [Option.map_eq_none_iff] at hs
  apply machine.run_append hc
  change ((machine.instruction (f v) (heads y)).map (fun i => (i.1,applyOps i.2 y))).bind
    (machine.run 0) = _
  rw [e, call, hs]
  rfl

theorem load (a : Nat) (xs ys : Tape) :
    back.Halts (2*(field a).length+2)
      (Fields.clean (.header false) xs (field a ++ ys))
      (Fields.clean .done (field a ++ xs) ys) :=
  ⟨flip_run cp (copy_field a ys xs).1, rfl⟩

theorem order (a b : Nat) (xs ys : Tape) :
    rev.Halts (2*(field a).length + 4*(field b).length + 4)
      (Swap.clean .headA xs (field a ++ (field b ++ ys)))
      (Swap.clean .done xs (field b ++ (field a ++ ys))) :=
  ⟨flip_run Swap.machine (Swap.run a b ys xs).1, rfl⟩

def clean (q : State) (x y : Tape) : Config State := (q,⟨x,[],[],y⟩)

def operand (s : Bool) (a b : Nat) := s :: (field a ++ field b)

theorem apply_mul (a b : Nat) (xs ys : Tape) :
    ∃ t, 2*t ≤ 7 * Arithmetic.time .mul (field a ++ field b).length +
        6 * (field a ++ field b).length + 18 ∧
      mul.Halts t (Apply.clean (.header true) (field a ++ (field b ++ xs)) ys)
        (Apply.clean .done xs (field (a*b) ++ ys)) := by
  rw [← List.append_assoc]
  exact Apply.run .mul a b xs ys

theorem digits_mul (a b : Nat) : digits (a*b) ≤ digits a + digits b := by
  apply digits_le (by unfold digits; omega)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self

theorem field_mul (a b : Nat) :
    (field (a*b)).length + 1 ≤ (field a).length + (field b).length := by
  have := digits_mul a b
  rw [length_field,length_field,length_field]
  omega

theorem length_result (x y : Rat) :
    (result x y).length + 3 ≤ (ratField x ++ ratField y).length := by
  have hn := field_mul x.num.natAbs y.num.natAbs
  have hd := field_mul x.den y.den
  simp only [result,ratField,List.length_append,List.length_cons]
  omega

def time (s : Nat) := 14 * Arithmetic.time .mul s + 22*s + 90

private theorem time_mono {s t : Nat} (h : s ≤ t) :
    Arithmetic.time .mul s ≤ Arithmetic.time .mul t := by
  rw [Arithmetic.time, Arithmetic.time]
  have := Nat.mul_le_mul h (Nat.mul_le_mul_left 3 h)
  omega

set_option maxHeartbeats 800000 in
theorem run (s t : Bool) (a b c d : Nat) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    ∃ n, 2*n ≤ time l ∧ machine.Halts n
      (clean start (operand s a b ++ operand t c d ++ xs) ys)
      (clean done xs (operand (s ^^ t) (a*c) (b*d) ++ ys)) := by
  let r := s ^^ t
  let rest := operand t c d ++ xs
  have ha := invoke cp (saveA s) (saveB s (.header false)) (fun _ _ => rfl)
    (copy_field a (field b ++ rest) ys)
  have hb := invoke cp (saveB s) (signB s) (fun _ _ => rfl)
    (copy_field b rest (field a ++ ys))
  have hi : machine.run 1 (clean start (operand s a b ++ operand t c d ++ xs) ys) =
      some (clean (saveA s (.header false)) (field a ++ (field b ++ rest)) ys) := by
    rw [List.append_assoc,operand,List.cons_append,List.append_assoc]
    rfl
  have h₀ := machine.run_append (machine.run_append hi ha) hb
  have hj : machine.run 1 (clean (signB s) rest (field b ++ (field a ++ ys))) =
      some (clean (orderB r .headA) (field c ++ (field d ++ xs)) (field b ++ (field a ++ ys))) := by
    unfold rest
    rw [operand,List.cons_append,List.append_assoc]
    rfl
  have hc := invoke Swap.machine (orderB r) (loadB r (.header false)) (fun _ _ => rfl)
    (Swap.run c d xs (field b ++ (field a ++ ys)))
  have hd := invoke back (loadB r) (mulB r (.header true)) (fun _ _ => rfl)
    (load b (field d ++ (field c ++ xs)) (field a ++ ys))
  have h₁ := machine.run_append (machine.run_append (machine.run_append h₀ hj) hc) hd
  obtain ⟨u,hu,hu'⟩ := apply_mul b d (field c ++ xs) (field a ++ ys)
  have he := invoke mul (mulB r) (orderA r .headA) (fun _ _ => rfl) hu'
  have hf := invoke rev (orderA r) (loadA r (.header false)) (fun _ _ => rfl)
    (order (b*d) a (field c ++ xs) ys)
  have hg := invoke back (loadA r) (mulA r (.header true)) (fun _ _ => rfl)
    (load a (field c ++ xs) (field (b*d) ++ ys))
  have h₂ := machine.run_append (machine.run_append (machine.run_append h₁ he) hf) hg
  obtain ⟨v,hv,hv'⟩ := apply_mul a c xs (field (b*d) ++ ys)
  have hh := invoke mul (mulA r) (emit r) (fun _ _ => rfl) hv'
  have hk : machine.run 1 (clean (emit r) xs (field (a*c) ++ (field (b*d) ++ ys))) =
      some (clean done xs (operand (s ^^ t) (a*c) (b*d) ++ ys)) := by
    rw [operand,List.cons_append,List.append_assoc]
    rfl
  have h₃ := machine.run_append (machine.run_append h₂ hh) hk
  refine ⟨_, ?_, h₃, rfl⟩
  have hl := field_mul b d
  let l := (operand s a b ++ operand t c d).length
  have h₀l : l = (field a).length+(field b).length+(field c).length+(field d).length+2 := by
    simp only [l,operand,List.length_append,List.length_cons]
    omega
  have h₁l := time_mono (show (field b ++ field d).length ≤ l by rw [List.length_append]; omega)
  have h₂l := time_mono (show (field a ++ field c).length ≤ l by rw [List.length_append]; omega)
  rw [time]
  rw [List.length_append] at hu hv h₁l h₂l
  unfold l at *
  omega


/-- Two consecutive signed inputs, one exact unreduced output. All other
data in the two streams survive and both auxiliary tapes are blank again. -/
theorem multiply (x y : Rat) (xs ys : Tape) :
    let l := (ratField x ++ ratField y).length
    ∃ n ≤ time l, (compile machine).Halts n
      (setup (clean start (ratField x ++ ratField y ++ xs) ys))
      (setup (clean done xs (result x y ++ ys))) ∧
      readRat (result x y ++ ys) = (x*y, ys) := by
  obtain ⟨n,hn,h⟩ := run (sign x) (sign y) x.num.natAbs x.den y.num.natAbs y.den xs ys
  exact ⟨_, hn, simulate _ h, read_result x y ys⟩

theorem computes (x y : Rat) :
    let l := (ratField x ++ ratField y).length
    let tm := compile machine
    let input := setup (clean start (ratField x ++ ratField y) [])
    ∃ n ≤ time l, tm.Halts n input (setup (clean done [] (result x y))) ∧
      readRat (result x y) = (x*y, []) ∧
      ∀ k ≤ n, ∀ z, tm.run k input = some z → space z.2 ≤ l + 4*time l + 4 := by
  intro l tm input
  obtain ⟨n,hn,h,hr⟩ := multiply x y [] []
  rw [List.append_nil, List.append_nil] at h
  rw [List.append_nil] at hr
  refine ⟨n, hn, h, hr, ?_⟩
  intro k hk z hz
  have hs := tm.run_space hz
  simp only [input, clean, setup, space, layout, span_strip, List.length_nil] at hs
  unfold space l
  omega

end IntervalSums.Machine.Product
