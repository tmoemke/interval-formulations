/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateRun

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the letters from their emissions

Each position is queried by a single traversal. A successful result
does not require a default letter or an equality test on letters.
-/
namespace IntervalSums.Enumerate
open Protocol Ordinary

set_option synthInstance.maxSize 4096
set_option maxRecDepth 3000

variable {n H D m : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}

def letter (i : Fin n) : Move n A → List A
  | .take j b => if j = i then [b] else []
  | _ => []

def collect (i : Fin n) : Flow.Tree (Decorated.Tuple P X δ H D W) → List A
  | .leaf t => letter i (move (Decorated.base t))
  | .unary t y => letter i (move (Decorated.base t)) ++ collect i y
  | .split t y z => letter i (move (Decorated.base t)) ++ (collect i y ++ collect i z)

private theorem letter_sum (i : Fin n) (f : A → ℝ) (t : Tuple P X δ H D) :
    ((letter i (move t)).map f).sum = emit (fun j b => if j=i then f b else 0) t := by
  unfold emit
  cases move t <;> simp [letter]
  split <;> simp

theorem collect_sum (i : Fin n) (f : A → ℝ) (t : Flow.Tree (Decorated.Tuple P X δ H D W)) :
    ((collect i t).map f).sum =
      (Decorated.forget t).total (emit (fun j b => if j=i then f b else 0)) := by
  induction t <;> simp only [collect,List.map_append,List.sum_append,letter_sum,
    Decorated.forget,Flow.Tree.total, *]

variable {x : Word n A} {t : Flow.Tree (Decorated.Tuple P X δ H D W)}

theorem collect_eq
    (h : ∀ f, (Decorated.forget t).total (emit f) = ∑ i, f i (x i)) (i : Fin n) :
    collect i t = [x i] := by
  have hh (f : A → ℝ) : ((collect i t).map f).sum = f (x i) := by
    rw [collect_sum,h]
    simp
  have hl : (collect i t).length = 1 := by
    have hu := hh (fun _ => 1)
    simpa using hu
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hl
  classical
  have h₁ := hh (fun a => if a = x i then 1 else 0)
  rw [hb]
  simp [hb] at h₁
  exact congrArg (fun y => [y]) h₁

def extract (t : Flow.Tree (Decorated.Tuple P X δ H D W)) : Option (Word n A) :=
  if h : ∀ i, (collect i t).head?.isSome then
    some (fun i => (collect i t).head?.get (h i))
  else none

theorem extract_eq
    (h : ∀ f, (Decorated.forget t).total (emit f) = ∑ i, f i (x i)) :
    extract t = some x := by
  have hh (i : Fin n) : (collect i t).head?.isSome := by rw [collect_eq h]; rfl
  rw [extract,dif_pos hh]
  congr 1
  funext i
  simp [collect_eq h]

def word [DecidableEq S] (hD : 0 < D) (s : Input S) (a : Input A)
    (judge : Test P X δ H D W) (roots : Roots P X δ H D W)
    (f : Decorated.Tuple P X δ H D W → ℚ) : Option (Word n A) :=
  (run hD s a judge roots f).answer.bind fun z => extract z.1

end IntervalSums.Enumerate
