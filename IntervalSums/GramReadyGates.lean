/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramConjunction
public import IntervalSums.UniformKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Assembling a header gate from its individual positions

A position includes both endpoint responses in the compressed case.
The product of its tests runs on the same derivation as the transcript
readers. The state bound counts every location, including vacant ones.
-/
namespace IntervalSums.Signed.Gram

def GateFit {T : Type} (m : ℕ) (g : Test T) : Prop :=
  Flow.TreeGram.Bits g.read ∧
  g.states ≤ 2 ^ (Upper.NamedKey.ExpandedPositions.width 16 m * Full.cap m * 5)

end IntervalSums.Signed.Gram

namespace IntervalSums.TurnRead.Physical.Build.Closed.Position
open Finset Flow.TreeGram Signed.Gram Upper Upper.NamedKey Upper.Uniform

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {T : Type}

structure Piece (T : Type) where
  read : Test T
  bits : Bits read.read
  states : read.states ≤ 2^5

def fixed (p : Bool) : Piece T :=
  ⟨Test.fixed (if p then 1 else 0), Bits.constant (Bit.indicator _),
    by rw [Test.states_fixed]; decide⟩

def together (f : Location m 16 → Piece T) : Test T :=
  Test.allOf fun j => (f j).read

theorem together_fit (f : Location m 16 → Piece T) : GateFit m (together f) := by
  refine ⟨Bits.productOf (D := fun j => (f j).read.read) (fun j => (f j).bits),?_⟩
  refine (Test.states_all (fun j => (f j).read) (fun j => (f j).states)).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_mul,Nat.mul_comm 5]

abbrev Full (n m M : ℕ) (T : Type) :=
  T → Location m 16 → Option (ShortHeader.Code n m M) → Piece T

abbrev Coded (n m : ℕ) (T : Type) :=
  T → Location m 16 → Option (Stub n m) →
    Comparison.Seed _ (zero_lt_one.trans (scale_gt n m)) →
    (Bool → Script (Uniform.scale n m) (Uniform.scale n m)) → Piece T

def localGate (f : Full n m M T) : T → FullKey n m M 16 → Test T :=
  fun v w => together (fun j => f v j (w j.1 j.2))

def codedGate (f : Coded n m T) :
    T → Skeleton n m 16 → Comparison.Seed _ (zero_lt_one.trans (scale_gt n m)) →
    (Location m 16 × Bool → Script (Uniform.scale n m) (Uniform.scale n m)) → Test T :=
  fun v w s e => together (fun j => f v j (w j) s (fun b => e (j,b)))

theorem localGate_fit (f : Full n m M T) : ∀ v w, GateFit m (localGate f v w) :=
  fun _ _ => together_fit _

theorem codedGate_fit (f : Coded n m T) : ∀ v w s e, GateFit m (codedGate f v w s e) :=
  fun _ _ _ _ => together_fit _

open Classical in
theorem together_value (f : Location m 16 → Piece T) (x : Flow.Tree T)
    (p : Location m 16 → Prop) [DecidablePred p]
    (h : ∀ j, ((f j).read.eval x : ℝ) = if p j then 1 else 0) :
    ((together f).eval x : ℝ) = if ∀ j, p j then 1 else 0 := by
  rw [together,Test.eval_all,Rat.cast_prod]
  simp only [h,prod_ite_zero,prod_const_one,mem_univ,forall_const]

open Classical in
theorem localGate_value (f : Full n m M T) (x : Flow.Tree T) (v : T)
    (w y : FullKey n m M 16)
    (h : ∀ j, ((f v j (w j.1 j.2)).read.eval x : ℝ) =
      if w j.1 j.2 = y j.1 j.2 then 1 else 0) :
    ((localGate f v w).eval x : ℝ) = if w = y then 1 else 0 := by
  refine (together_value (fun j => f v j (w j.1 j.2)) x (fun j => w j.1 j.2 = y j.1 j.2) h).trans ?_
  exact if_congr ⟨fun a => funext fun i => funext fun j => a (i,j),by rintro rfl _; rfl⟩ rfl rfl

open Classical in
theorem codedGate_value (f : Coded n m T) (x : Flow.Tree T) (v : T)
    (w : Skeleton n m 16) (s : Comparison.Seed _ (zero_lt_one.trans (scale_gt n m)))
    (e : Location m 16 × Bool → Script (Uniform.scale n m) (Uniform.scale n m))
    (y : FullKey n m M 16) (ref : Fin 16 → Source m → ℝ)
    (h : ∀ j, ((f v j (w j) s (fun b => e (j,b))).read.eval x : ℝ) =
      if skeleton y j = w j ∧ ∀ b, Script.accepts s (e (j,b)) (points ref y (j,b))
      then 1 else 0) :
    ((codedGate f v w s e).eval x : ℝ) =
      if skeleton y = w ∧ ∀ j, Script.accepts s (e j) (points ref y j) then 1 else 0 := by
  refine (together_value (fun j => f v j (w j) s (fun b => e (j,b))) x (fun j => skeleton y j = w j ∧
    ∀ b, Script.accepts s (e (j,b)) (points ref y (j,b))) h).trans ?_
  refine if_congr ⟨fun a => ⟨funext fun j => (a j).1,fun j => (a j.1).2 j.2⟩,?_⟩ rfl rfl
  exact fun a j => ⟨congrFun a.1 j,fun b => a.2 (j,b)⟩

end IntervalSums.TurnRead.Physical.Build.Closed.Position
