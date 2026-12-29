/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PathRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From local row equations to the source test in the comparison bound

The two arms at a meeting have separate entries. Equalities are
required along each arm. At a split the target entries may retain
additional restrictions. At the bottom of the source arm we compare
against the projected source tables. Every inequality is checked on
one raw mark and one record from its pivot path.
-/
namespace IntervalSums.Comparison.Pivot.Band.PathData
open Classical Finset Flow Decorated MeetingRoute
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Anchor.Cell} {C I O : Type}
    [Fintype I] [Fintype O] {B : Type} {k : ℕ} {W : Rules B}
    {n H E : ℕ} {A S Y Z : Type} [Fintype S] [Fintype A] [Fintype B]
    {P : Instance n A S Y Z} {X : Fin n → A → ℕ} {δ : ℝ} {j : Fin (perfect a).size}

def LE (w w' : Rows a D d f U c j) : Prop :=
  ∀ v y, ∀ e ∈ Stable.visible (perfect a) 1 a U {j}, w v y e ≤ w' v y e

def blank (_v : PathData a D d f c j) : Weights a d U := fun _ _ => 0

def TracksAt (s : Decorated.State n H E S B)
    (w : Tuple P X δ H E W → Rows a D d f U c j) :=
  ∀ v y, ∀ e ∈ Stable.visible (perfect a) 1 a U {j},
    Conserved (grammar P X δ H E W) s (fun b => w b v y e)

variable (turn : B → Fin (2^k)) (h : ℕ) (side : Bool) (p q : List Bool)
    (F G : Tuple P X δ H E W → Rows a D d f U c j)

structure Arms : Prop where
  length : p.length = q.length
  fits : p.length+1 ≤ k
  nonneg : ∀ b, LE blank (F b)
  target : ∀ b, LE blank (G b)
  up : ∀ s, onPath turn h s 0 0 (side :: p) → TracksAt s F
  down : ∀ s, onPath turn h s 0 0 ((!side) :: q) → TracksAt s G
  gap : ∀ b, blocked turn h b 1 side.toNat p → LE (F b) blank
  absent : ∀ b, MarkRoute.source (h+p.length+1) (src b) →
    sends (!side) b → ¬ sends side b → LE (G b) blank
  split : ∀ b, MarkRoute.source (h+p.length+1) (src b) →
    (∃ v u, kids b = .split v u) → LE (G b) (F b)

variable {turn h side p q F G} (α r : I → ℝ) (t : Seed U hU) (i : I)
    (u : O → Full a D d f c) (L : ∀ o, Full.Tables (u o) C U hU)
    (atTuple : O → Tuple P X δ H E W)
    (cut : Fin (n+1)) (event : Tuple P X δ H E W → ℝ)

theorem Arms.reaches (A : Arms turn h side p q F G)
    (bottom : ∀ b, MarkRoute.source h (src b) → LE (F b) (Full.pathRows u L atTuple t j b))
    (start : ∀ b, TargetRoute.visit cut h (src b) →
      event b ≤ if visit turn h (q.length+1) (address (!side).toNat q) (src b)
        then total α r t i (G b) else 0) :
    Reaches turn cut h (Full.atSource α r u L atTuple t i (Full.markNo a j)) event := by
  refine Or.inr ⟨fun b => total α r t i (F b),fun b => total α r t i (G b),side,p,q,?_,?_⟩
  · refine ⟨A.length,A.fits,fun b => total_nonneg α r t i (A.nonneg b),
      fun b => total_nonneg α r t i (A.target b),
      fun s hs => total_balance α r t i _ s F (A.up s hs),
      fun s hs => total_balance α r t i _ s G (A.down s hs),?_,?_,
      fun b hb hs => total_mono α r t i (A.split b hb hs),start⟩
    · intro b hb
      exact le_antisymm ((total_mono α r t i (A.gap b hb)).trans_eq (total_zero ..))
        (total_nonneg α r t i (A.nonneg b))
    · intro b hb hs hn
      exact le_antisymm ((total_mono α r t i (A.absent b hb hs hn)).trans_eq (total_zero ..))
        (total_nonneg α r t i (A.target b))
  intro b hb
  rw [Full.atSource_path]
  exact total_mono α r t i (bottom b hb)

end
end IntervalSums.Comparison.Pivot.Band.PathData
