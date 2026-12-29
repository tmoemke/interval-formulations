/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapReach

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The LP described by the printed balance columns
Subtypes of listed rows and columns are used directly as index sets.
All coordinates, including real additive objectives, share the same LP. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord CutCommonWord.Grammar Flow
open scoped Classical
noncomputable section

variable {S R A D : Type} {G : Grammar S R A}

namespace Listing
variable (F : Listing G)

instance nodeFinite : Fintype F.Node :=
  Fintype.ofList F.nodes.attach (by simp)

instance arcFinite : Fintype F.Arc :=
  Fintype.ofList F.arcs.attach (by simp)

theorem part_column (e : S → Machine.Tape) (a : A → Machine.Tape) (t : F.Arc) :
    Machine.table (part (e ∘ Subtype.val) a) (F.grammar.parts t) =
      Machine.table (part e a) (G.parts t.val) := by
  rw [← F.erase_parts t,Machine.table,Machine.table,List.map_map]
  apply congrArg Machine.rows
  apply congrArg (fun f => List.map f (F.parts t))
  funext p
  cases p <;> rfl

/-- Row and column enumeration agrees with the sparse balance system of
the restricted grammar, entry for entry and in the original order. -/
theorem correct_columns (e : S → Machine.Tape) (b : R → Machine.Tape)
    (a : A → Machine.Tape) (v : R → Machine.Tape) :
    Machine.table (column F.grammar (e ∘ Subtype.val) (b ∘ Subtype.val) a (v ∘ Subtype.val))
      F.arcs.attach = Machine.table (column G e b a v) F.arcs := by
  unfold Machine.table
  apply congrArg Machine.rows
  refine Eq.trans ?_ (List.attach_map_val (f := column G e b a v))
  apply List.map_congr_left
  intro t _
  rw [column,F.part_column]
  rfl

def projected (g : D → R → ℝ) (y : D → ℝ) : Prop :=
  ∃ (ρ : F.Node → ℝ) (a : F.Arc → ℝ), F.grammar.Feasible ρ a ∧
    ∀ d, y d = ∑ t, a t * g d t.val

theorem formulation (g : D → R → ℝ) (y : D → ℝ) :
    F.projected g y ↔
      ∃ K : Law (Result R A), K.Normal ∧ K.Supports (fun x => Accepted G x.1 x.2) ∧
        ∀ d, y d = K.avg (total (g d)) := by
  constructor
  · rintro ⟨ρ,a,h,ha⟩
    refine ⟨h.law.map (fun x => (x.1.map Subtype.val,x.2)),h.normal,
      fun i hi => F.equivalent.mpr ⟨_,h.supports i hi,rfl⟩,fun d => ?_⟩
    rw [ha,Law.map_avg]
    refine (h.avg_total (g d ∘ Subtype.val)).symm.trans ?_
    apply h.law.avg_congr
    intro i hi
    exact congrArg List.sum (List.map_map ..).symm
  · rintro ⟨K,hn,hs,hy⟩
    have pick (x : Result R A) : ∃ ts : List F.Arc,
        Accepted G x.1 x.2 → Accepted F.grammar ts x.2 ∧ ts.map Subtype.val = x.1 := by
      by_cases h : Accepted G x.1 x.2
      · obtain ⟨vs,hv⟩ := F.equivalent.mp h
        exact ⟨vs,fun _ => hv⟩
      · exact ⟨[],fun e => (h e).elim⟩
    choose z hz using pick
    let K' := K.map (fun x => (z x,x.2))
    have hs' : K'.Supports (fun x => Accepted F.grammar x.1 x.2) :=
      fun i hi => (hz _ (hs i hi)).1
    obtain ⟨ρ,a,ha,e⟩ := of_law K' hn hs'
    refine ⟨ρ,a,ha,fun d => ?_⟩
    rw [hy,← e (fun t => g d t.val)]
    unfold K'
    rw [Law.map_avg]
    apply K.avg_congr
    intro i hi
    change ((K.draw i).1.map (g d)).sum = ((z (K.draw i)).map (g d ∘ Subtype.val)).sum
    rw [← List.map_map,(hz _ (hs i hi)).2]

theorem same [Fintype S] [Fintype R] [DecidableEq S] (g : D → R → ℝ) (y : D → ℝ) :
    F.projected g y ↔ ∃ ρ a, G.Feasible ρ a ∧ ∀ d, y d = ∑ t, a t * g d t := by
  rw [F.formulation]
  constructor
  · rintro ⟨K,hn,hs,hy⟩
    obtain ⟨ρ,a,h,e⟩ := of_law K hn hs
    exact ⟨ρ,a,h,fun d => (hy d).trans (e _)⟩
  · rintro ⟨ρ,a,h,e⟩
    exact ⟨h.law,h.normal,h.supports,fun d => (e d).trans (h.avg_total _).symm⟩

theorem size [Fintype S] [Fintype R] :
    Fintype.card F.Arc + 4 * Fintype.card F.Node + 2 ≤
      Fintype.card R + 4 * Fintype.card S + 2 := by
  have a : Fintype.card F.Arc ≤ Fintype.card R :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have b : Fintype.card F.Node ≤ Fintype.card S :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega
end Listing

namespace Book
variable {n : ℕ} {L : Layout G n} {P : Config n} (B : Book L P)

def printed (g : D → R → ℝ) := B.deck.projected (fun d => g d ∘ L.erase P)

theorem correct (g : D → R → ℝ) :
    (∀ y, L.hull P g (P.C*P.h) y → B.printed g y) ∧
    (∀ y, B.printed g y → L.hull P g 0 y) := by
  letI : Fintype S := Fintype.ofList B.ss.data B.ss.complete
  letI : Fintype R := Fintype.ofList B.tt.data B.tt.complete
  constructor
  · intro y h
    exact (B.deck.same _ y).mpr (L.lift_complete P g h)
  · intro y h
    exact L.lift_sound P g ((B.deck.same _ y).mp h)

theorem size [Fintype S] [Fintype R] :
    Fintype.card B.deck.Arc + 4 * Fintype.card B.deck.Node + 2 ≤
      (Fintype.card R + 4 * Fintype.card S) *
      2 ^ (200 * Machine.digits P.C * (1 + P.T/P.C)) + 2 :=
  B.deck.size.trans (L.inequalities P)

end Book
end
end IntervalSums.Adaptive.Cap
