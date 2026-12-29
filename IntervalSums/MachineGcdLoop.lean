/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSumFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Euclid's algorithm as a finite loop over binary fields

The first field is the divisor. Its first three bits distinguish zero,
one and larger values. We restore all inspected bits before invoking
the loop body. The body replaces a positive divisor a and a dividend b
by b % a and a. When the divisor is zero, return the second field.

After two iterations the new divisor is strictly below half the original
divisor. The bound counts transitions on the two-sided streams and charges
for reading the stopping condition and for writing the answer.
-/
namespace IntervalSums.Machine.GcdLoop
open Fields SumProgram

inductive State (Q : Type) where
  | start | second | third | endWidth | first
  | call (q : Q)
  | output (q : Fields.Phase)
  deriving DecidableEq, Repr

open State
variable (p : Prog)

def machine : Control (State p.State) where
  enumerate _ := [start,second,third,endWidth,first] ++ p.machine.states.map call ++
    (fields Fields.copy).states.map output
  complete v := by
    cases v with
    | call q => exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (p.machine.complete q)))
    | output q => exact List.mem_append_right _ (List.mem_map_of_mem ((fields Fields.copy).complete q))
    | _ => apply List.mem_append_left; apply List.mem_append_left; simp
  instruction q h :=
    match q with
    | .start => some (second, ⟨.pop,.stay,.stay,.stay⟩)
    | .second => h.src.map fun b => if b then (first, Arithmetic.idle)
        else (third, ⟨.pop,.stay,.stay,.stay⟩)
    | .third => h.src.map fun b => if b then (endWidth, Arithmetic.idle)
        else (output (.header false), ⟨.pop,.stay,.stay,.stay⟩)
    | .endWidth => some (first, ⟨.push false,.stay,.stay,.stay⟩)
    | .first => some (call p.start, ⟨.push true,.stay,.stay,.stay⟩)
    | .call s =>
      match p.machine.instruction s h with
      | some (s',a) => some (call s',a)
      | none => some (start,Arithmetic.idle)
    | .output s => lift (fields Fields.copy) output s h

def clean {Q : Type} (q : State Q) (x y : Tape) := (q,streams x y)

theorem finish (b : Nat) (xs ys : Tape) :
    (machine p).Halts (2*size b+5) (clean start (cons 0 (cons b xs)) ys)
      (clean (output .done) xs (cons b ys)) := by
  have he : (machine p).run 3 (clean start (cons 0 (cons b xs)) ys) =
      some (clean (output (.header false)) (cons b xs) ys) := rfl
  have h := halt_lift (fields Fields.copy) (machine p) output
    (fun _ _ => rfl) (copy_field b xs ys)
  rw [show 2*size b + 5 = 3 + (2*(field b).length + 2) by unfold size; omega]
  exact ⟨(machine p).run_append he h.1,h.2⟩

theorem positive (a : Nat) (ha : 0 < a) (xs ys : Tape) :
    ∃ k ≤ 5, (machine p).run k (clean start (cons a xs) ys) =
      some (clean (call p.start) (cons a xs) ys) := by
  by_cases h : a = 1
  · subst a
    exact ⟨5, Nat.le_refl _, rfl⟩
  have hh : 0 < a.log2 := by
    apply Nat.pos_of_ne_zero
    intro e
    have q := Nat.lt_log2_self (n := a)
    rw [show a.log2 = 0 by omega] at q
    change a < 2 at q
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have he : ∃ z, cons a xs = true :: true :: z := by
    unfold cons field unary digits
    rw [hj,List.replicate_succ,List.replicate_succ]
    exact ⟨_, rfl⟩
  obtain ⟨z,hz⟩ := he
  rw [hz]
  exact ⟨3, by decide, rfl⟩

theorem invoke {t : Nat} {x y u v : Tape} (h : Runs p t x y u v) :
    ∃ k ≤ t+1, (machine p).run k (clean (call p.start) x y) = some (clean start u v) := by
  obtain ⟨n,hn,q,h,hs⟩ := h
  have hi := p.machine.lift_run (machine p) call (by
    intro a b c d he
    change (match p.machine.instruction a b with
      | some (c',d') => some (call c',d')
      | none => some (start,Arithmetic.idle)) = _
    rw [he]) h
  have he : (machine p).run 1 (clean (call q) u v) = some (clean start u v) := by
    rw [Control.step,Option.map_eq_none_iff] at hs
    change p.machine.instruction q (heads (streams u v)) = none at hs
    change ((match p.machine.instruction q (heads (streams u v)) with
      | some (c,d) => some (call c,d)
      | none => some (start,Arithmetic.idle)).map
      (fun i : State p.State × Four Op => (i.1,applyOps i.2 (streams u v)))).bind
      ((machine p).run 0) = _
    rw [hs]
    rfl
  exact ⟨n+1,by omega,(machine p).run_append hi he⟩

theorem size_mono {a b : Nat} (h : a ≤ b) : size a ≤ size b := by
  have hd : digits a ≤ digits b := digits_le (by unfold digits; omega)
    (Nat.lt_of_le_of_lt h Nat.lt_log2_self)
  unfold size
  rw [length_field,length_field]
  omega

theorem half {a r : Nat} (hr : 0 < r) (ha : r < a) : 2 * (a % r) < a := by
  have h₀ := Nat.mod_lt a hr
  have h₁ : a % r ≤ a-r := by
    rw [Nat.mod_eq_sub_mod (Nat.le_of_lt ha)]
    exact Nat.mod_le _ _
  omega

/-- The arithmetic subroutine is only invoked on positive divisors. -/
def Body (l c : Nat) : Prop :=
  ∀ (a b : Nat), 0 < a → size a + size b ≤ l → ∀ xs ys,
    Runs p c (cons a (cons b xs)) ys (cons (b%a) (cons a xs)) ys

variable {l c : Nat}

def budget (l c : Nat) := c + 2*l + 6

theorem once (h : Body p l c) (a b : Nat) (ha : 0 < a) (hl : size a + size b ≤ l)
    (xs ys : Tape) :
    ∃ n ≤ budget l c, (machine p).run n (clean start (cons a (cons b xs)) ys) =
      some (clean start (cons (b%a) (cons a xs)) ys) := by
  obtain ⟨i,hi,hu⟩ := positive p a ha (cons b xs) ys
  obtain ⟨j,hj,hv⟩ := invoke p (h a b ha hl xs ys)
  exact ⟨_, by unfold budget; omega, (machine p).run_append hu hv⟩

theorem loop (h : Body p l c) (k a b : Nat) (ha : a < 2 ^ k) (hl : size a + size b ≤ l)
    (xs ys : Tape) :
    ∃ n ≤ (2*k+1)*budget l c, (machine p).Halts n (clean start (cons a (cons b xs)) ys)
      (clean (output .done) xs (cons (Nat.gcd a b) ys)) := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at ha
    rw [show a = 0 by omega, Nat.gcd_zero_left]
    exact ⟨_,by rw [show 2*0+1 = 1 by rfl,Nat.one_mul]; unfold budget; omega, finish p b xs ys⟩
  | succ k ih =>
    rw [show 2*(k+1)+1 = 1+1+(2*k+1) by omega, Nat.add_mul, Nat.add_mul,
      Nat.one_mul]
    by_cases hz : a = 0
    · subst a
      rw [Nat.gcd_zero_left]
      exact ⟨_,by unfold budget; omega, finish p b xs ys⟩
    have hp := Nat.pos_of_ne_zero hz
    obtain ⟨i,hi,hu⟩ := once p h a b hp hl xs ys
    have hr : size (b%a) + size a ≤ l := by
      have := size_mono (Nat.mod_le b a)
      omega
    rw [Nat.gcd_rec a b]
    by_cases hy : b%a = 0
    · rw [hy, Nat.gcd_zero_left]
      rw [hy] at hu
      have hs := finish p a xs ys
      exact ⟨_, by unfold budget at *; omega, (machine p).run_append hu hs.1, hs.2⟩
    have hpos := Nat.pos_of_ne_zero hy
    obtain ⟨j,hj,hv⟩ := once p h (b%a) a hpos hr xs ys
    have hs : a%(b%a) < 2 ^ k := by
      have := half hpos (Nat.mod_lt b hp)
      rw [Nat.pow_succ] at ha
      omega
    have hd : size (a%(b%a)) + size (b%a) ≤ l := by
      have := size_mono (Nat.mod_le a (b%a))
      omega
    obtain ⟨m,hm,hw⟩ := ih (a%(b%a)) (b%a) hs hd
    rw [Nat.gcd_rec (b%a) a]
    exact ⟨_, by omega, (machine p).run_append ((machine p).run_append hu hv) hw.1, hw.2⟩

theorem run (h : Body p l c) (a b : Nat) (hl : size a + size b ≤ l) (xs ys : Tape) :
    ∃ n ≤ l * budget l c, (machine p).Halts n (clean start (cons a (cons b xs)) ys)
      (clean (output .done) xs (cons (Nat.gcd a b) ys)) := by
  obtain ⟨n,hn,hs⟩ := loop p h (digits a) a b Nat.lt_log2_self hl xs ys
  have hw : 2*digits a+1 ≤ l := by
    unfold size at hl
    rw [length_field] at hl
    omega
  exact ⟨n,Nat.le_trans hn (Nat.mul_le_mul_right _ hw),hs⟩

end IntervalSums.Machine.GcdLoop
