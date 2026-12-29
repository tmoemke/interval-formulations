/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A single machine for every grammar, coefficient vector and capacity

The control is fixed before the input types, their sizes, and the choice
of injective names. The index used in the proof is never on tape. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine Multitape SumProgram
noncomputable section

/-- Bundle input types only to eliminate their universe from the family index. -/
private structure Request where
  S : Type
  R : Type
  A : Type
  n : ℕ
  G : Grammar S R A
  L : Layout G n
  P : Config n
  book : Book L P

private def rate (d : Request) :=
  200 * digits d.P.C * (1 + d.P.T/d.P.C)

theorem Book.uniform :
    ∃ (p : Prog) (k : ℕ), ∀ {S R A : Type} {n : ℕ} {G : Grammar S R A}
        {L : Layout G n} {P : Config n} (B : Book L P),
      let tm := compile p.machine
      let src := setup (p.start, streams B.input [])
      ∃ j ≤ B.time k, ∃ q, tm.Halts j src (setup (q,streams B.output [])) ∧
        ∀ s ≤ j, ∀ u, tm.run s src = some u →
          space u.2 ≤ B.input.length + 4*(B.time k) + 4 := by
  let I := {x : Tape × Tape × ℕ // ∃ d : Request,
    d.book.input = x.1 ∧ d.book.output = x.2.1 ∧ rate d = x.2.2}
  let D : I → Request := fun i => Classical.choose i.property
  have hd (i : I) : (D i).book.input = i.val.1 ∧
      (D i).book.output = i.val.2.1 ∧ rate (D i) = i.val.2.2 :=
    Classical.choose_spec i.property
  obtain ⟨p,k,h⟩ := Book.tapes (fun i => (D i).book)
  refine ⟨p,k,?_⟩
  intro S R A n G L P B
  let d : Request := ⟨S,R,A,n,G,L,P,B⟩
  let i : I := ⟨(B.input,B.output,rate d),d,rfl,rfl,rfl⟩
  have hi := h i
  simp only [Book.time] at hi
  have hr := (hd i).2.2
  unfold rate at hr
  rw [(hd i).1,(hd i).2.1,hr] at hi
  exact hi

/-- The printed rational lift satisfies the sandwich and the size bound
at the same time as the four-tape guarantee. -/
theorem capacity_tapes :
    ∃ (p : Prog) (k : ℕ), ∀ {S R A : Type} [Fintype S] [Fintype R]
        {n d : ℕ} {G : Grammar S R A} {L : Layout G n} {P : Config n}
        (B : Book L P) (g : Fin d → R → ℚ),
      let a := B.rational g
      let f := fun j t => (g j t : ℝ)
      let tm := compile p.machine
      let src := setup (p.start, streams a.input [])
      (∀ y, L.hull P f (P.C*P.h) y → a.printed f y) ∧
      (∀ y, a.printed f y → L.hull P f 0 y) ∧
      Fintype.card a.deck.Arc + 4 * Fintype.card a.deck.Node + 2 ≤
        (Fintype.card R + 4 * Fintype.card S) *
          2 ^ (200 * digits P.C * (1 + P.T/P.C)) + 2 ∧
      ∃ j ≤ a.time k, ∃ q, tm.Halts j src (setup (q,streams a.output [])) ∧
        ∀ s ≤ j, ∀ u, tm.run s src = some u →
          space u.2 ≤ a.input.length + 4*(a.time k) + 4 := by
  obtain ⟨p,k,h⟩ := Book.uniform
  refine ⟨p,k,?_⟩
  intro S R A _ _ n d G L P B g a f tm src
  exact ⟨(a.correct f).1,(a.correct f).2,a.size,h a⟩

end
end IntervalSums.Adaptive.Cap
