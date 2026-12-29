/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineProduct
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing arbitrary signed fractions

The three fields of an operand are a sign, an unsigned numerator and a positive
denominator. They need not be reduced. Both signs of zero are allowed.

For inputs of magnitudes a/b and c/d, interchange a and b and temporarily
replace the first sign by zero. The multiplication program now returns the
second sign and the two cross products bc and ad. Its proof holds even for
a = 0, since its control only multiplies natural fields. No division by a is
used. For equal signs compare ad and bc. For opposite signs compare zero and
their sum. Reverse the comparison exactly when the second sign is negative.

The output is a canonical natural field, one for strict inequality and zero
otherwise. The controls preserve both stream suffixes.
-/
namespace IntervalSums.Machine.Compare
open Fields Multitape
open Product (operand)

def value (s : Bool) (a b : Nat) : Rat :=
  Rat.divInt (if s then -(a : Int) else (a : Int)) (b : Int)

theorem read (s : Bool) (a b : Nat) (xs : Tape) :
    readRat (operand s a b ++ xs) = (value s a b,xs) := by
  simp only [operand,List.cons_append,List.append_assoc,readRat,List.tail_cons,
    List.headD_cons,read_field]
  rfl

def left (s t : Bool) (x : Nat) := if s ^^ t then 0 else x
def right (s t : Bool) (x y : Nat) := if s ^^ t then y+x else y
def test (t : Bool) (i j : Nat) : Bool := if t then decide (j < i) else decide (i < j)

theorem test_correct (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
    test t (left s t (a*d)) (right s t (a*d) (b*c)) =
      decide (value s a b < value t c d) := by
  have hh : value s a b < value t c d ↔
      (if s then -((a*d : Nat) : Int) else ((a*d : Nat) : Int)) <
      (if t then -((b*c : Nat) : Int) else ((b*c : Nat) : Int)) := by
    rw [← not_le, value, value, Rat.divInt_le_divInt (Int.natCast_pos.mpr hd)
      (Int.natCast_pos.mpr hb), not_le, Nat.mul_comm b c, Int.natCast_mul, Int.natCast_mul]
    cases s <;> cases t <;> simp [Int.neg_mul]
  cases s <;> cases t <;> simp only [test,left,right, Bool.xor_false, Bool.xor_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  all_goals
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,hh]
    simp only [Bool.false_eq_true,if_true,if_false]
    omega

inductive State where
  | start
  | swapFirst (s : Bool) (q : Swap.State)
  | insert (s : Bool)
  | cross (s : Bool) (q : Product.State)
  | signs (s : Bool)
  | loadFirst (t : Bool) (q : Fields.Phase)
  | loadSecond (t : Bool) (q : Fields.Phase)
  | sum (t : Bool) (q : Apply.State)
  | zeroBit (t : Bool)
  | zeroEnd (t : Bool)
  | zeroHead (t : Bool)
  | order (t : Bool)
  | swap (q : Swap.State)
  | compare (q : Apply.State)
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

def add := flipped (Apply.machine .add)
def less := Apply.machine (.sub true)

def machine : Control State where
  enumerate _ := [start,insert true,insert false,signs true,signs false,
    zeroBit true,zeroBit false,zeroEnd true,zeroEnd false,zeroHead true,zeroHead false,
    order true,order false,done] ++
    group Swap.machine swapFirst ++ group Product.machine cross ++
    group Product.back loadFirst ++ group Product.back loadSecond ++ group add sum ++
    Swap.machine.states.map swap ++ less.states.map State.compare
  complete v := by
    cases v with
    | start | done =>
      repeat apply List.mem_append_left
      decide
    | insert s | signs s | zeroBit s | zeroEnd s | zeroHead s | order s =>
      repeat apply List.mem_append_left
      cases s <;> decide
    | swap q => exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (Swap.machine.complete q)))
    | compare q => exact List.mem_append_right _ (List.mem_map_of_mem (less.complete q))
    | swapFirst s q | cross s q | loadFirst s q | loadSecond s q | sum s q =>
      repeat first | exact List.mem_append_right _ (mem_group _ _ s q)
                   | apply List.mem_append_left
  instruction q h :=
    match q with
    | .start => h.src.map fun s => (swapFirst s .headA,⟨.pop,.stay,.stay,.stay⟩)
    | .swapFirst s v => call Swap.machine (swapFirst s) v h (insert s)
    | .insert s => some (cross s .start,⟨.push false,.stay,.stay,.stay⟩)
    | .cross s v => call Product.machine (cross s) v h (signs s)
    | .signs s => h.dst.map fun t =>
      (if s ^^ t then sum t (.header true) else loadFirst t (.header false),
        ⟨.stay,.stay,.stay,.pop⟩)
    | .loadFirst t v => call Product.back (loadFirst t) v h (loadSecond t (.header false))
    | .loadSecond t v => call Product.back (loadSecond t) v h (order t)
    | .sum t v => call add (sum t) v h (zeroBit t)
    | .zeroBit t => some (zeroEnd t,⟨.push false,.stay,.stay,.stay⟩)
    | .zeroEnd t => some (zeroHead t,⟨.push false,.stay,.stay,.stay⟩)
    | .zeroHead t => some (order t,⟨.push true,.stay,.stay,.stay⟩)
    | .order t => some (if t then swap .headA else .compare (.header true),Arithmetic.idle)
    | .swap v => call Swap.machine swap v h (.compare (.header true))
    | .compare v => call less State.compare v h done
    | .done => none

def clean (q : State) (x y : Tape) : Config State := (q,⟨x,[],[],y⟩)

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

theorem cross_run (s t : Bool) (a b c d : Nat) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    ∃ n, 2*n ≤ Product.time l + 8*l + 16 ∧
      machine.run n (clean start (operand s a b ++ operand t c d ++ xs) ys) =
      some (clean (signs s) xs (operand t (b*c) (a*d) ++ ys)) := by
  let z := operand t c d ++ xs
  have hi : machine.run 1 (clean start (operand s a b ++ operand t c d ++ xs) ys) =
      some (clean (swapFirst s .headA) (field a ++ (field b ++ z)) ys) := by
    rw [List.append_assoc,operand,List.cons_append,List.append_assoc]
    rfl
  have hs := invoke Swap.machine (swapFirst s) (insert s) (fun _ _ => rfl)
    (Swap.run a b z ys)
  have he : machine.run 1 (clean (insert s) (field b ++ (field a ++ z)) ys) =
      some (clean (cross s .start) (operand false b a ++ operand t c d ++ xs) ys) := by
    rw [List.append_assoc,operand,List.cons_append,List.append_assoc]
    rfl
  obtain ⟨n,hn,h⟩ := Product.run false t b a c d xs ys
  have hp := invoke Product.machine (cross s) (signs s) (fun _ _ => rfl) h
  have eq : (false ^^ t) = t := by cases t <;> rfl
  rw [eq] at hp
  refine ⟨_, ?_, machine.run_append (machine.run_append (machine.run_append hi hs) he) hp⟩
  have el : (operand false b a ++ operand t c d).length =
      (operand s a b ++ operand t c d).length := by
    simp only [operand,List.length_append,List.length_cons]
    omega
  rw [el] at hn
  simp only [operand, List.length_append, List.length_cons] at hn ⊢
  omega

theorem add_run (x y : Nat) (xs ys : Tape) :
    ∃ t, 2*t ≤ 76 * ((field x).length + (field y).length) + 144 ∧
      add.Halts t (Apply.clean (.header true) xs (field y ++ (field x ++ ys)))
        (Apply.clean .done (field (y+x) ++ xs) ys) := by
  obtain ⟨n,hn,h⟩ := Apply.run .add y x ys xs
  rw [List.append_assoc] at h
  rw [List.length_append, Arithmetic.time] at hn
  exact ⟨n,by omega, flip_run _ h.1,rfl⟩

theorem signs_run (s t : Bool) (x y : Nat) (xs ys : Tape) :
    ∃ n, 2*n ≤ 76*((field x).length + (field y).length) + 154 ∧
      machine.run n (clean (signs s) xs (operand t y x ++ ys)) =
      some (clean (order t) (field (left s t x) ++ (field (right s t x y) ++ xs)) ys) := by
  rw [operand, List.cons_append, List.append_assoc]
  have hi : machine.run 1 (clean (signs s) xs (t :: (field y ++ (field x ++ ys)))) =
      some (clean (if s ^^ t then sum t (.header true) else loadFirst t (.header false))
        xs (field y ++ (field x ++ ys))) := by
    cases s <;> cases t <;> rfl
  cases hst : s ^^ t with
  | false =>
    rw [hst, if_neg (by decide : false ≠ true)] at hi
    have ha := invoke Product.back (loadFirst t) (loadSecond t (.header false))
      (fun _ _ => rfl) (Product.load y xs (field x ++ ys))
    have hb := invoke Product.back (loadSecond t) (order t)
      (fun _ _ => rfl) (Product.load x (field y ++ xs) ys)
    simp only [left,right,hst,Bool.false_eq_true,if_false]
    exact ⟨_, by omega, machine.run_append (machine.run_append hi ha) hb⟩
  | true =>
    rw [hst, if_pos rfl] at hi
    obtain ⟨n,hn,h⟩ := add_run x y xs ys
    have ha := invoke add (sum t) (zeroBit t) (fun _ _ => rfl) h
    have hb : machine.run 3 (clean (zeroBit t) (field (y+x) ++ xs) ys) =
        some (clean (order t) (field 0 ++ (field (y+x) ++ xs)) ys) := rfl
    simp only [left,right,hst,if_true]
    exact ⟨_, by omega, machine.run_append (machine.run_append hi ha) hb⟩

theorem less_run (i j : Nat) (xs ys : Tape) :
    ∃ n, 2*n ≤ 76*((field i).length + (field j).length) + 146 ∧
      machine.run n (clean (.compare (.header true)) (field i ++ (field j ++ xs)) ys) =
      some (clean done xs (field (decide (i<j)).toNat ++ ys)) := by
  obtain ⟨n,hn,h⟩ := Apply.run (.sub true) i j xs ys
  rw [List.append_assoc] at h
  rw [List.length_append, Arithmetic.time] at hn
  exact ⟨_, by omega, invoke less State.compare done (fun _ _ => rfl) h⟩

theorem order_run (t : Bool) (i j : Nat) (xs ys : Tape) :
    ∃ n, 2*n ≤ 84*((field i).length + (field j).length) + 158 ∧
      machine.run n (clean (order t) (field i ++ (field j ++ xs)) ys) =
      some (clean done xs (field (test t i j).toNat ++ ys)) := by
  cases t with
  | false =>
    have hi : machine.run 1 (clean (order false) (field i ++ (field j ++ xs)) ys) =
        some (clean (.compare (.header true)) (field i ++ (field j ++ xs)) ys) := rfl
    obtain ⟨n,hn,h⟩ := less_run i j xs ys
    exact ⟨_,by omega,machine.run_append hi h⟩
  | true =>
    have hi : machine.run 1 (clean (order true) (field i ++ (field j ++ xs)) ys) =
        some (clean (swap .headA) (field i ++ (field j ++ xs)) ys) := rfl
    have hs := invoke Swap.machine swap (.compare (.header true)) (fun _ _ => rfl)
      (Swap.run i j xs ys)
    obtain ⟨n,hn,h⟩ := less_run j i xs ys
    exact ⟨_,by omega,machine.run_append (machine.run_append hi hs) h⟩

theorem field_add (x y : Nat) :
    (field (x+y)).length ≤ (field x).length + (field y).length + 1 := by
  have hx : x < 2 ^ (digits x + digits y) :=
    (show x < 2 ^ digits x from Nat.lt_log2_self).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hy : y < 2 ^ (digits x + digits y) :=
    (show y < 2 ^ digits y from Nat.lt_log2_self).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hs : digits (x+y) ≤ digits x+digits y+1 := by
    apply digits_le (by omega)
    rw [Nat.pow_succ]
    omega
  rw [length_field,length_field,length_field]
  omega

theorem length_pair (s t : Bool) (x y : Nat) :
    (field (left s t x)).length + (field (right s t x y)).length ≤
      (field x).length + (field y).length + 4 := by
  have h := field_add y x
  have hz : (field 0).length = 3 := rfl
  unfold left right
  split <;> omega

/-- An explicit quadratic bound in the combined encoded input length. -/
def time (l : Nat) := Product.time l + 168*l + 664

theorem run (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    ∃ n, 2*n ≤ time l ∧ machine.Halts n
      (clean start (operand s a b ++ operand t c d ++ xs) ys)
      (clean done xs (field (decide (value s a b < value t c d)).toNat ++ ys)) := by
  obtain ⟨i,hi,hu⟩ := cross_run s t a b c d xs ys
  obtain ⟨j,hj,hv⟩ := signs_run s t (a*d) (b*c) xs ys
  obtain ⟨k,hk,hw⟩ := order_run t (left s t (a*d)) (right s t (a*d) (b*c)) xs ys
  rw [test_correct s t a b c d hb hd] at hw
  refine ⟨_, ?_, machine.run_append (machine.run_append hu hv) hw, rfl⟩
  have h₀ := Product.field_mul a d
  have h₁ := Product.field_mul b c
  have h₂ := length_pair s t (a*d) (b*c)
  rw [time]
  simp only [operand,List.length_append,List.length_cons] at hi ⊢
  omega

/-- Compare arbitrary signed fractions, including unreduced products. -/
theorem fractions (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (xs ys : Tape) :
    let l := (operand s a b ++ operand t c d).length
    ∃ n ≤ time l, (compile machine).Halts n
      (setup (clean start (operand s a b ++ operand t c d ++ xs) ys))
      (setup (clean done xs (field (decide (value s a b < value t c d)).toNat ++ ys))) := by
  obtain ⟨n,hn,h⟩ := run s t a b c d hb hd xs ys
  exact ⟨_,hn,simulate _ h⟩

theorem value_rat (x : Rat) : value (Product.sign x) x.num.natAbs x.den = x := by
  have h := read (Product.sign x) x.num.natAbs x.den []
  change readRat (ratField x ++ []) = _ at h
  rw [read_ratField] at h
  exact (Prod.mk.inj h).1.symm

theorem value_product (x y : Rat) :
    value (Product.sign x ^^ Product.sign y) (x.num.natAbs*y.num.natAbs) (x.den*y.den) = x*y := by
  have h := read (Product.sign x ^^ Product.sign y) (x.num.natAbs*y.num.natAbs) (x.den*y.den) []
  change readRat (Product.result x y ++ []) = _ at h
  rw [Product.read_result] at h
  exact (Prod.mk.inj h).1.symm

/-- Two unreduced products may be compared without cancelling or normalizing
either numerator, denominator or sign. -/
theorem products (a b c d : Rat) (xs ys : Tape) :
    let l := (Product.result a b ++ Product.result c d).length
    ∃ n ≤ time l, (compile machine).Halts n
      (setup (clean start (Product.result a b ++ Product.result c d ++ xs) ys))
      (setup (clean done xs (field (decide (a*b < c*d)).toNat ++ ys))) := by
  have h := fractions (Product.sign a ^^ Product.sign b) (Product.sign c ^^ Product.sign d)
    (a.num.natAbs*b.num.natAbs) (a.den*b.den) (c.num.natAbs*d.num.natAbs) (c.den*d.den)
    (Nat.mul_pos a.den_pos b.den_pos) (Nat.mul_pos c.den_pos d.den_pos) xs ys
  rw [value_product,value_product] at h
  exact h

theorem rationals (x y : Rat) (xs ys : Tape) :
    let l := (ratField x ++ ratField y).length
    ∃ n ≤ time l, (compile machine).Halts n
      (setup (clean start (ratField x ++ ratField y ++ xs) ys))
      (setup (clean done xs (field (decide (x < y)).toNat ++ ys))) := by
  have h := fractions (Product.sign x) (Product.sign y) x.num.natAbs x.den
    y.num.natAbs y.den x.den_pos y.den_pos xs ys
  rw [value_rat,value_rat] at h
  exact h

/-- Count successful transitions, stopping at the first missing instruction
or at the given bound. This is a measurement of a run of the stated machine. -/
def steps (p : Control Q) : Nat → Config Q → Nat
  | 0, _ => 0
  | fuel+1, x =>
    match p.step x with
    | none => 0
    | some y => steps p fuel y + 1

theorem steps_eq (p : Control Q) {n fuel : Nat} {x y : Config Q}
    (h : p.Halts n x y) (hle : n ≤ fuel) : steps p fuel x = n := by
  induction n generalizing x fuel with
  | zero =>
    have e : x = y := Option.some.inj h.1
    cases fuel with
    | zero => rfl
    | succ k => rw [steps,e,h.2]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hr := h.1
      rw [Control.run] at hr
      obtain ⟨z,e,hz⟩ := Option.bind_eq_some_iff.mp hr
      rw [steps,e]
      exact congrArg Nat.succ (ih (fuel := k) ⟨hz,h.2⟩ (by omega))

def elapsed (x : Tape) := 2 * steps machine (time x.length) (clean start x [])

/-- Exact transition count and a bound on every intermediate tape layout. -/
theorem computes (s t : Bool) (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
    let x := operand s a b ++ operand t c d
    let tm := compile machine
    let input := setup (clean start x [])
    elapsed x ≤ time x.length ∧ tm.Halts (elapsed x) input
      (setup (clean done [] (field (decide (value s a b < value t c d)).toNat))) ∧
        ∀ k ≤ elapsed x, ∀ z, tm.run k input = some z →
          space z.2 ≤ x.length + 4*elapsed x + 4 := by
  intro x tm input
  obtain ⟨n,hn,h⟩ := run s t a b c d hb hd [] []
  rw [List.append_nil, List.append_nil] at h
  have he : elapsed x = 2*n := by
    unfold elapsed x
    rw [steps_eq machine h (by omega)]
  rw [he]
  refine ⟨hn, simulate _ h, ?_⟩
  intro k hk z hz
  have hs := tm.run_space hz
  simp only [input,clean,setup,space,layout,span_strip,List.length_nil] at hs
  unfold space
  omega

end IntervalSums.Machine.Compare
