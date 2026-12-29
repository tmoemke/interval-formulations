/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDotWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite loop over an interleaved list of rational fields

Move the unary count to the destination and initialize the accumulator
to zero on the input. Each iteration removes one count bit and then
invokes a program on three fields. The program leaves a new accumulator
on the input and preserves the remaining count on the destination.
The loop may therefore use all four stacks inside the update.
-/
namespace IntervalSums.Machine.Dot.Loop
open Fields SumProgram

inductive State (Q : Type) where
  | start | readCount | seed (i : Fin 7) | again | call (q : Q) | output (q : Fields.Phase)
  deriving DecidableEq, Repr

open State
variable (p : Prog)

def machine : Control (State p.State) where
  enumerate _ := [start, readCount, again] ++ List.ofFn (seed : Fin 7 → State p.State) ++
    p.machine.states.map call ++ (fields Fields.copy).states.map output
  complete v := by
    cases v with
    | call q => exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (p.machine.complete q)))
    | output q => exact List.mem_append_right _ (List.mem_map_of_mem ((fields Fields.copy).complete q))
    | seed i => exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    | _ =>
      repeat apply List.mem_append_left
      simp
  instruction q h :=
    match q with
    | .start => some (readCount, ⟨.stay,.stay,.stay,.push false⟩)
    | .readCount => h.src.map fun b => if b then (readCount, ⟨.pop,.stay,.stay,.push true⟩)
        else (seed 0, ⟨.pop,.stay,.stay,.stay⟩)
    | .seed 0 => some (seed 1, ⟨.push true,.stay,.stay,.stay⟩)
    | .seed 1 => some (seed 2, ⟨.push false,.stay,.stay,.stay⟩)
    | .seed 2 => some (seed 3, ⟨.push true,.stay,.stay,.stay⟩)
    | .seed 3 => some (seed 4, ⟨.push false,.stay,.stay,.stay⟩)
    | .seed 4 => some (seed 5, ⟨.push false,.stay,.stay,.stay⟩)
    | .seed 5 => some (seed 6, ⟨.push true,.stay,.stay,.stay⟩)
    | .seed 6 => some (again, ⟨.push false,.stay,.stay,.stay⟩)
    | .again => h.dst.map fun b => if b then (call p.start, ⟨.stay,.stay,.stay,.pop⟩)
        else (output .sign, ⟨.stay,.stay,.stay,.pop⟩)
    | .call s =>
      match p.machine.instruction s h with
      | some (s',a) => some (call s',a)
      | none => some (again,Arithmetic.idle)
    | .output s => lift (fields Fields.copy) output s h

def clean {Q : Type} (q : State Q) (x y : Tape) := (q,streams x y)

theorem count_run (k : Nat) (xs ys : Tape) :
    (machine p).run (k+1) (clean readCount (unary k ++ xs) ys) =
      some (clean (seed 0) xs (List.replicate k true ++ ys)) := by
  induction k generalizing ys with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary,List.replicate_succ],
      List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ih (true :: ys)

theorem prepare (k : Nat) (xs ys : Tape) :
    (machine p).run (k+9) (clean start (unary k ++ xs) ys) =
      some (clean again (ratField 0 ++ xs) (unary k ++ ys)) := by
  have h := count_run p k xs (false :: ys)
  have f : (machine p).run 7 (clean (seed 0) xs (List.replicate k true ++ false :: ys)) =
      some (clean again (ratField 0 ++ xs) (unary k ++ ys)) := by
    rw [unary, List.append_assoc, List.singleton_append]
    rfl
  have g := (machine p).run_append h f
  exact g

theorem finish (a : Rat) (xs ys : Tape) :
    (machine p).Halts (2*(ratField a).length+4)
      (clean again (ratField a ++ xs) (false :: ys))
      (clean (output .done) xs (ratField a ++ ys)) := by
  have h := halt_lift (fields Fields.copy) (machine p) output
    (fun _ _ => rfl) (copy_rat a xs ys)
  exact ⟨h.1,h.2⟩

theorem invoke {t : Nat} {x y u v : Tape} (h : Runs p t x y u v) :
    ∃ k ≤ t+2, (machine p).run k (clean again x (true :: y)) = some (clean again u v) := by
  obtain ⟨n,hn,q,h,hs⟩ := h
  have hi := p.machine.lift_run (machine p) call (by
    intro a b c d he
    change (match p.machine.instruction a b with
      | some (c',d') => some (call c',d')
      | none => some (again,Arithmetic.idle)) = _
    rw [he]) h
  have he : (machine p).run 1 (clean (call q) u v) = some (clean again u v) := by
    rw [Control.step,Option.map_eq_none_iff] at hs
    change p.machine.instruction q (heads (streams u v)) = none at hs
    change ((match p.machine.instruction q (heads (streams u v)) with
      | some (c,d) => some (call c,d)
      | none => some (again,Arithmetic.idle)).map
      (fun i : State p.State × Four Op => (i.1,applyOps i.2 (streams u v)))).bind
      ((machine p).run 0) = _
    rw [hs]
    rfl
  have g := (machine p).run_append hi he
  exact ⟨n+2,by omega,g⟩

/-- The arithmetic routine may be replaced by any one with the same
field interface and growth bound. The parameter s measures available
bits and is used in the proof only. -/
def Updates (f : Rat → Pair → Rat) (cost : Nat → Nat) : Prop :=
  ∀ (s : Nat) (a x y : Rat) (xs ys : Tape),
    width a + (ratField x ++ ratField y).length ≤ s →
    width (f a (x,y)) ≤ width a + (ratField x ++ ratField y).length ∧
    Runs p (cost s) (ratField a ++ ((ratField x ++ ratField y) ++ xs)) ys
      (ratField (f a (x,y)) ++ xs) ys

variable {f : Rat → Pair → Rat} {cost : Nat → Nat}

theorem iterations (h : Updates p f cost) (s : Nat) (a : Rat) (pairs : List Pair)
    (xs ys : Tape) (hw : width a + (body pairs).length ≤ s) :
    ∃ k ≤ pairs.length * (cost s + 2) + (8*s+10), (machine p).Halts k
      (clean again (ratField a ++ (body pairs ++ xs)) (unary pairs.length ++ ys))
      (clean (output .done) xs (ratField (pairs.foldl f a) ++ ys)) := by
  induction pairs generalizing a with
  | nil =>
    have ha := encoded_upper a
    refine ⟨_, ?_, finish p a xs ys⟩
    simp only [List.length_nil, Nat.zero_mul]
    omega
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    have e : body ((x,y)::pairs) = (ratField x ++ ratField y) ++ body pairs := rfl
    rw [e, List.length_append] at hw
    obtain ⟨hwidth, hcall⟩ := h s a x y (body pairs ++ xs) (unary pairs.length ++ ys) (by omega)
    obtain ⟨t, ht, h₁⟩ := invoke p hcall
    obtain ⟨u, hu, h₂, hs⟩ := ih (f a (x,y)) (by omega)
    rw [e, List.append_assoc (ratField x ++ ratField y), List.length_cons,
      show unary (pairs.length+1) = true :: unary pairs.length by
        simp [unary, List.replicate_succ], List.cons_append, List.foldl_cons, Nat.succ_mul]
    exact ⟨_, by omega, (machine p).run_append h₁ h₂, hs⟩

def stackTime (cost : Nat → Nat) (s : Nat) := s*(cost s+2) + 9*s + 19

theorem run (h : Updates p f cost) (pairs : List Pair) (xs ys : Tape) :
    ∃ t ≤ stackTime cost (input pairs).length, (machine p).Halts t
      (clean start (input pairs ++ xs) ys)
      (clean (output .done) xs (ratField (pairs.foldl f 0) ++ ys)) := by
  let s := (input pairs).length
  have he : s = pairs.length + 1 + (body pairs).length := length_input pairs
  have h₀ := prepare p pairs.length (body pairs ++ xs) ys
  obtain ⟨k, hk, h₁, hf⟩ := iterations p h s 0 pairs xs ys (by rw [width_zero]; omega)
  have hc := Nat.mul_le_mul_right (cost s + 2) (show pairs.length ≤ s by omega)
  rw [input, List.append_assoc]
  refine ⟨_, ?_, (machine p).run_append h₀ h₁, hf⟩
  change _ ≤ s*(cost s+2) + 9*s + 19
  omega

end IntervalSums.Machine.Dot.Loop
