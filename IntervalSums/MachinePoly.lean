/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePipe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform polynomial bounds on the four-tape machine

An index can include validity proofs and can depend on the input size.
Neither it nor the size bound is passed to the control. Only the encoded
argument is on the initial tape. The exponent and program are fixed before
the index is chosen.
-/
namespace IntervalSums.Machine
open Fields Multitape SumProgram

variable {ι κ : Type} {R f g : ι → Nat}

def Bound (R f : ι → Nat) : Prop := ∃ k : Nat, ∀ i, f i ≤ (R i+2)^k

theorem Bound.base (R : ι → Nat) : Bound R R :=
  ⟨1,fun i => by rw [Nat.pow_one]; omega⟩

theorem Bound.const (R : ι → Nat) (c : Nat) : Bound R (fun _ => c) :=
  ⟨c,fun i => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) _)⟩

theorem Bound.mono (h : Bound R f) (e : ∀ i, g i ≤ f i) : Bound R g := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun i => Nat.le_trans (e i) (h i)⟩

theorem Bound.mul (hf : Bound R f) (hg : Bound R g) :
    Bound R (fun i => f i*g i) := by
  obtain ⟨j,h⟩ := hf
  obtain ⟨k,l⟩ := hg
  exact ⟨j+k, fun i => by rw [Nat.pow_add]; exact Nat.mul_le_mul (h i) (l i)⟩

theorem Bound.add (hf : Bound R f) (hg : Bound R g) :
    Bound R (fun i => f i+g i) := by
  obtain ⟨j,h⟩ := hf
  obtain ⟨k,l⟩ := hg
  refine ⟨j+k+1, fun i => ?_⟩
  have a := Nat.le_trans (h i) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right j k))
  have b := Nat.le_trans (l i) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left k j))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add a b) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem Bound.scale (hf : Bound R f) (c : Nat) : Bound R (fun i => c*f i) :=
  (Bound.const R c).mul hf

theorem Bound.inc (hf : Bound R f) (c : Nat) : Bound R (fun i => f i+c) :=
  hf.add (Bound.const R c)

theorem Bound.pow (hf : Bound R f) (c : Nat) : Bound R (fun i => f i^c) := by
  obtain ⟨k,h⟩ := hf
  exact ⟨k*c, fun i => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (h i) c⟩

theorem Bound.trans (hf : Bound R f) (hg : Bound f g) : Bound R g := by
  obtain ⟨d,h⟩ := hg
  exact ((hf.inc 2).pow d).mono h

theorem Bound.pull (h : Bound R f) (a : κ → ι) :
    Bound (fun j => R (a j)) (fun j => f (a j)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun j => h (a j)⟩

abbrev Short (R : ι → Nat) (x : ι → Tape) := Bound R (fun i => (x i).length)

/-- A single finite control and a polynomial in the indicated resources.
Explicitly include the input size, which is needed for duplication. -/
structure PT (R : ι → Nat) (x y : ι → Tape) : Prop where
  input : Short R x
  run : ∃ (p : Prog) (t : ι → Nat), Bound R t ∧ ∀ i, Runs p (t i) (x i) [] (y i) []

variable {x y z : ι → Tape}

theorem PT.tapes (h : PT R x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      ∃ j ≤ (R i+2)^k, ∃ q, tm.Halts j src (setup (q,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          space b.2 ≤ (x i).length + 4*(R i+2)^k + 4 := by
  obtain ⟨p,t,ht,hp⟩ := h.run
  obtain ⟨k,hk⟩ := ht.scale 2
  refine ⟨p,k, fun i => ?_⟩
  intro tm src
  obtain ⟨j,hj,q,hq⟩ := (hp i).tapes
  refine ⟨j,Nat.le_trans hj (hk i),q,hq,?_⟩
  intro a ha b hb
  have hs := tm.run_space hb
  have hx : 2*t i ≤ (R i+2)^k := hk i
  simp only [src,streams,setup,space,layout,span_strip,List.length_nil] at hs
  unfold space
  omega

theorem PT.output (h : PT R x y) : Short R y := by
  obtain ⟨p,k,hk⟩ := h.tapes
  apply (h.input.add ((((Bound.base R).inc 2).pow k).scale 4) |>.inc 4).mono
  intro i
  obtain ⟨j,_,q,hq,hs⟩ := hk i
  have := hs j (Nat.le_refl _) _ hq.1
  simp only [setup,space,layout,streams,span_strip,List.length_nil] at this
  omega

theorem PT.pull (h : PT R x y) (a : κ → ι) :
    PT (fun j => R (a j)) (fun j => x (a j)) (fun j => y (a j)) := by
  obtain ⟨p,t,ht,hp⟩ := h.run
  exact ⟨h.input.pull a,p,_,ht.pull a,fun j => hp (a j)⟩

theorem PT.relax {S : ι → Nat} (h : PT R x y) (e : Bound S R) : PT S x y := by
  obtain ⟨p,t,ht,hp⟩ := h.run
  exact ⟨e.trans h.input,p,t,e.trans ht,hp⟩

theorem PT.id (h : Short R x) : PT R x x := by
  refine ⟨h,single .stay,_,Bound.const R 1, fun i => ?_⟩
  exact ⟨1,Nat.le_refl _,true,rfl,rfl⟩

theorem PT.comp (h : PT R x y) (g : PT R y z) : PT R x z := by
  obtain ⟨p,t,ht,hp⟩ := h.run
  obtain ⟨q,u,hu,hq⟩ := g.run
  exact ⟨h.input,SumProgram.seq p q,_,(ht.inc 1).add hu,fun i => (hp i).seq (hq i)⟩

theorem PT.eq (h : PT R x y) (e : ∀ i, y i = z i) : PT R x z := funext e ▸ h

theorem PT.const (hx : Short R x) (v : Tape) : PT R x (fun _ => v) := by
  induction v with
  | nil =>
    exact ⟨hx,Pipe.wipe,_,(hx.scale 2).inc 1, fun i => Pipe.wipe_run (x i) []⟩
  | cons b v ih =>
    obtain ⟨p,t,ht,hp⟩ := ih.run
    exact ⟨hx,SumProgram.seq p (rev (single (.push b))),_,(ht.inc 1).inc 1,
      fun i => (hp i).seq (emit b [] v).rev⟩

end IntervalSums.Machine
