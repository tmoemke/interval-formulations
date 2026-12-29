/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetBranches
public import IntervalSums.MachineListing
public import IntervalSums.MachineSingleOps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The finite list of output tags and its projections -/

namespace IntervalSums.Machine.Yield
open TurnRead.Physical.Direct Listing ReaderData Catalog Words.Dimensions

def arrow (A : Type) : A × A ≃ (Bool → A) where
  toFun z b := if b then z.2 else z.1
  invFun f := (f false,f true)
  left_inv _ := rfl
  right_inv f := by funext b; cases b <;> rfl

def twice {A : Type} (l : Listing A) := (l.prod l).rename (arrow A)

def spans (n : ℕ) : Listing (Span n) :=
  (fins (n+1) (Nat.succ_pos _)).prod (fins (n+1) (Nat.succ_pos _))

def tags (n m : ℕ) : Listing (Tag n m) :=
  let c := fins (2^m) (Nat.two_pow_pos _)
  let t := fins (2^Full.cap m) (Nat.two_pow_pos _)
  (twice bits.option).prod (t.prod (c.prod ((twice c).prod ((twice (spans n)).prod (spans n)))))

variable {ι : Type} {R n m : ι → ℕ} {x : ι → Tape}

theorem generate (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hb : Bound R (fun i => 2^m i)) :
    PT R x (fun i => table (tags (n i) (m i)).code (tags (n i) (m i)).input.data) := by
  have hc : Bound R (fun i => 2^Full.cap (m i)) :=
    ((hb.mul (Bound.const R 2)).pow 2).mono fun i => by
      rw [Full.cap,mul_comm 2,pow_mul,pow_succ 2 (m i)]
  have z := (tick_add hn (b := fun _ => 1) (PT.const hn.input _)).finRows
  have d := z.depProduct z
  have c := (hm.powTwo.ticksNat hb).finRows
  have t := ((Catalog.cap_pt hm).powTwo.ticksNat hc).finRows
  have u : PT R x (fun _ => (twice bits.option).tape) := PT.const hn.input _
  have f : PT R x (fun i => (twice (fins (2^m i) (Nat.two_pow_pos _))).tape) :=
    (c.depProduct c).eq (fun i => (rename_tape ((fins (2^m i) (Nat.two_pow_pos _)).prod (fins (2^m i) (Nat.two_pow_pos _))) (arrow _)).symm)
  have g : PT R x (fun i => (twice (spans (n i))).tape) :=
    (d.depProduct d).eq (fun i => (rename_tape ((spans (n i)).prod (spans (n i))) (arrow _)).symm)
  exact u.depProduct (t.depProduct (c.depProduct (f.depProduct (g.depProduct d))))

def pair {A : Type} (e : A → Tape) (f : Bool → A) := Frame.encode (e (f false)) (e (f true))

theorem atSide {A : ι → Type} {e : (i : ι) → A i → Tape}
    {f : (i : ι) → Bool → A i} (h : PT R x (fun i => pair (e i) (f i))) (b : Bool) :
    PT R x (fun i => e i (f i b)) := by
  cases b
  · exact h.left
  · exact h.right

def name {n m : ℕ} (τ : Tag n m) :=
  Frame.encode (pair (opt (fun b => [b])) τ.1) (Frame.encode (fin τ.2.1)
    (Frame.encode (fin τ.2.2.1) (Frame.encode (pair fin τ.2.2.2.1)
      (Frame.encode (pair (pairKey fin fin) τ.2.2.2.2.1) (pairKey fin fin τ.2.2.2.2.2)))))

theorem name_eq {n m : ℕ} : (tags n m).code = name := rfl

end IntervalSums.Machine.Yield
