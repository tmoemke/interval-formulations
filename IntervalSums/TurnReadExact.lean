/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnReadSample
public import IntervalSums.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realizing the turn readout

Remembering just k turns adds at most a factor (2^k+1)^3 to the
ordinary tuple bound. Each accepted word and shift admits this
decoration. The richer protocol for the compact dynamic program
already carries a turn field with exactly the same update rule.
-/
namespace IntervalSums.TurnRead
open Classical Decorated Flow
noncomputable section

set_option synthInstance.maxSize 2048

def rules (k : ℕ) : Rules (Fin (2^k)) where
  root b := b = Turns.memory k 0
  leaf _ _ _ := True
  node _ _ _ _ b x y :=
    (∀ a, x = some a → a = Turns.descend b false) ∧
    (∀ a, y = some a → a = Turns.descend b true)
  price _ _ _ _ := 0

theorem carries (k : ℕ) : Carries (rules k) id :=
  ⟨fun _ h => h,fun h => h⟩

private theorem annotate (k : ℕ) {T : Marks.Tree} {e l u : ℕ}
    (hs : T.Shape e l u) (b : Fin (2^k)) :
    ∃ x v, (∀ a, x = some a → a = b) ∧ (rules k).Annotated T e l u x v := by
  induction T generalizing e l u b with
  | gap =>
    rw [Marks.Tree.Shape] at hs
    subst u
    exact ⟨none,0,by simp,.gap⟩
  | leaf =>
    cases e with
    | succ e => simp [Marks.Tree.Shape] at hs
    | zero => exact ⟨some b,_,by simp,.leaf hs trivial⟩
  | node s Y Z ihL ihR =>
    cases e with
    | zero => simp [Marks.Tree.Shape] at hs
    | succ e =>
      obtain ⟨lt,_,_,hl,hr⟩ := hs
      obtain ⟨x,v,hx,ht⟩ := ihL hl (Turns.descend b false)
      obtain ⟨y,z,hy,hz⟩ := ihR hr (Turns.descend b true)
      exact ⟨some b,_,by simp,.node lt ⟨hx,hy⟩ ht hz⟩

variable {n H D : ℕ} {A S I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ}

/-- The new labels can be put on any *specified* ordinary derivation. -/
theorem lift (k : ℕ) {y : Flow.Tree (Ordinary.Tuple P X δ H D)}
    (hy : (Ordinary.grammar P X δ H D).Accepted y) :
    ∃ z, (grammar P X δ H D (rules k)).Accepted z ∧ forget z = y := by
  obtain ⟨_,_,hp,_⟩ := Ordinary.sound hy
  obtain ⟨x,v,hx,ht⟩ := annotate k hp.1 (Turns.memory k 0)
  cases x with
  | none => have he := ht.interval.2.1.mp rfl; omega
  | some b =>
    obtain ⟨z,hz,he,_⟩ := complete hy
      (show (rules k).Accepts (Ordinary.erase y) n H v from ⟨b,hx b rfl,ht⟩)
    exact ⟨z,hz,he⟩

/-- Erasing an annotation preserves the source and all child ports. -/
def eraseProjection (W : Rules B) :
    System.Projection (grammar P X δ H D W) (Ordinary.grammar P X δ H D) where
  state := Prod.fst
  tuple := base
  src _ := rfl
  kids t := by
    change Ordinary.kids (base t) = (pair _ _ (Ordinary.kids (base t))).map Prod.fst
    cases Ordinary.kids (base t) <;> rfl
  root _ h := h.1

theorem separated (W : Rules B) : (grammar P X δ H D W).RootsSeparate :=
  (eraseProjection W).rootsSeparate (System.ordinary_rootsSeparate P X δ H D)

theorem count [Fintype S] [Fintype A] (k : ℕ) (hD : 0 < D) :
    Fintype.card (Tuple P X δ H D (rules k)) ≤
      Ordinary.tupleBound n H D (Fintype.card S) (Fintype.card A) * (2^k+1)^3 := by
  simpa only [Fintype.card_fin] using
    tuple_bound (P := P) (X := X) (δ := δ) (H := H) (W := rules k) hD

variable [Fintype I] (P : Instance n A S I Z) {ε : ℝ}
    (V : Scale.Reduction n (Scale.scales P) ε)

abbrev base (k : ℕ) := grammar P (Ordinary.integerTable P V) (ε/8) V.H
  (Scale.digits ε) (rules k)

theorem exact (k : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1) {x : Word n A} (hx : P.Accepted x)
    (c : Fin (2^V.H)) :
    ∃ z, (base P V k).Accepted z ∧
      (∀ ia, z.total (fun t => Ordinary.indicator ia (Decorated.base t)) = letters x ia) ∧
      ∀ t, rank z t = (Scale.ranks P V x).r t + c.val := by
  obtain ⟨y,hy,hi,hp,hr⟩ := Ordinary.exact_shift P V hε hε' hx c.isLt
  obtain ⟨z,hz,he⟩ := lift k hy
  refine ⟨z,hz,fun ia => ?_,fun t => ?_⟩
  · rw [total_indicator,he,hi]
  · rw [rank,he]
    exact hr t

variable [Fintype Z]

omit [Fintype I] in
theorem protocol (L : Levels I H) (w : Z → ℝ) (m : ℕ) :
    Carries (Protocol.rules P L w m) (fun b => b.2.2) := by
  refine ⟨fun _ h => h,?_⟩
  intro e l s u b x y h
  change Protocol.step P L w e l s u b x y at h
  constructor
  · rintro a rfl
    exact h.2.1
  · rintro a rfl
    exact h.2.2.1

theorem compact (U : Scale.Reduction n (Scale.scales P) (ε/2)) (w : Z → ℝ)
    (t : Fin (n+1)) {h k : ℕ} (hh : h ≤ U.H+1) (hk : k ≤ 2*Full.cap (Optimization.exponent ε))
    (g : Fin (2^k) → ℝ) {z : Flow.Tree (Compact.Tuple P U w)}
    (hz : (Compact.grammar P U w).Accepted z) :
    z.total (observe (localRead (fun b => b.2.2) h t.val g)) =
      g (Turns.memory k (rank z t / 2^h)) :=
  read _ t g (protocol P (Scale.levels P U) w _) hk hh hz

end
end IntervalSums.TurnRead
