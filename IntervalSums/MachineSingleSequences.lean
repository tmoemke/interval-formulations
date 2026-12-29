/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePlan
public import IntervalSums.MachineCatalogTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Summing the boundary-count guesses in a panel or transcript -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Comparison.Pivot.Band Anchor.Subdivision.Slice.Rational
open Words.Dimensions Words.Threshold

variable {a h l o B : ι → ℕ} {r : (i : ι) → Fin (n i+1)}
    {p : (i : ι) → BlockPlan (n i)} {f : ι → ℕ → ℕ → ℚ}
    {g : (i : ι) → Sequences (a i) (B i) → ℚ}
    {u : (i : ι) → Sequences (a i) (B i) → ℕ → ℕ → ℚ}

def sequences (a B : ℕ) : Input (Sequences a B) :=
  let v := Enumerate.rows ((perfect a).size+1) B
  ⟨v.entries,v.nodup,v.listed⟩

theorem sequences_pt (hN : PT R x (fun i => ticks (perfect (a i)).size))
    (hB : PT R x (fun i => ticks (B i)))
    (hb : Bound R (fun i => Fintype.card (Sequences (a i) (B i)))) :
    PT R x (fun i => table Catalog.sorted (sequences (a i) (B i)).data) :=
  Catalog.rows_pt (succ hN) hB (fun _ => Nat.succ_pos _)
    (hb.mono (by intro i; rw [Enumeration.length]))

def Reads (R : ι → ℕ) (x : ι → Tape) (a B : ι → ℕ)
    (g : (i : ι) → Sequences (a i) (B i) → ℚ)
    (u : (i : ι) → Sequences (a i) (B i) → ℕ → ℕ → ℚ) : Prop :=
  ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (v : (i : κ) → Sequences (a (ix i)) (B (ix i))),
    PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => Catalog.sorted (v i)) →
    PT (R ∘ ix) y (fun i => ratField (g (ix i) (v i))) ∧
    Factors (R ∘ ix) y (fun i => (perfect (a (ix i))).size) (fun i => u (ix i) (v i))

theorem Ready.combine (hk : PT R x (fun i => ticks (k i)))
    (hH : PT R x (fun i => ticks (H i))) (ht : PT R x (fun i => ticks (p i).cut.val))
    (hh : PT R x (fun i => ticks (p i).height)) (hs : PT R x (fun i => choice (p i).side))
    (ha : PT R x (fun i => ticks (a i))) (hN : PT R x (fun i => ticks (perfect (a i)).size))
    (hB : PT R x (fun i => ticks (B i)))
    (hb : Bound R (fun i => Fintype.card (Sequences (a i) (B i))))
    (hu : Reads R x a B g u) :
    Ready R x (label) (fun i => (p i).combine (a i) (B i) (g i) (u i)) := by
  have he (i) : ((p i).combine (a i) (B i) (g i) (u i) : Test ((Tuple) i)) =
      Test.total (fun v => ((p i).batch (a i) (u i v)).times (g i v)) :=
    (p i).combine_eq (gate := g i) (factor := u i) rfl
      (fun _ _ h => congrArg (g i) (eq_of_heq h))
      (fun _ _ h _ _ => by rw [eq_of_heq h])
  simp only [he]
  apply Ready.total (sequences_pt hN hB hb) (fun _ => Catalog.sorted_inj)
  intro κ ix y v hy hv
  obtain ⟨hg,hf⟩ := hu ix _ v hy hv
  apply Ready.times _ hg
  exact Ready.blockBatch (hy.comp (hk.pull ix)) (hy.comp (hH.pull ix))
    (hy.comp (ht.pull ix)) (hy.comp (hh.pull ix)) (hy.comp (hs.pull ix))
    (hy.comp (ha.pull ix)) (hy.comp (hN.pull ix)) hf

theorem Ready.batch
    (hk : PT R x (fun i => ticks (k i))) (hr : PT R x (fun i => ticks (r i).val))
    (hh : PT R x (fun i => ticks (h i))) (hl : PT R x (fun i => ticks (l i)))
    (ho : PT R x (fun i => field (o i))) (ha : PT R x (fun i => ticks (a i)))
    (hN : PT R x (fun i => ticks (perfect (a i)).size))
    (hB : PT R x (fun i => ticks (B i)))
    (hb : Bound R (fun i => Fintype.card (Sequences (a i) (B i))))
    (hu : Reads R x a B g u) :
    Ready R x (label) (fun i => Anchor.Subdivision.Slice.Rational.batch (a i) (r i)
      (h i) (l i) (o i) (B i) (g i) (u i)) := by
  let body := fun i v => (test (Automaton.descendantBatch (r i) (h i+l i)
    (Finset.range (perfect (a i)).size) (fun _ => l i) (fun _ => o i)
    (fun _ => a i) (fun j => j+1) (u i v)) : Test ((Tuple) i)).times (g i v)
  have he (i) : (Anchor.Subdivision.Slice.Rational.batch (a i) (r i)
      (h i) (l i) (o i) (B i) (g i) (u i) : Test ((Tuple) i)) =
      Test.total (body i) :=
    batch_eq (a i) (r i) (h i) (l i) (o i)
      (gate := g i) (factor := u i) (gate' := g i) (factor' := u i) rfl
      (fun _ _ h => congrArg (g i) (eq_of_heq h))
      (fun _ _ h _ _ => by rw [eq_of_heq h])

  simp only [he]
  apply Ready.total (sequences_pt hN hB hb) (fun _ => Catalog.sorted_inj)
  intro κ ix y v hy hv
  obtain ⟨hg,hf⟩ := hu ix _ v hy hv
  apply Ready.times _ hg
  exact Ready.descendantBatch (hy.comp (hk.pull ix)) (hy.comp (hr.pull ix))
    (hy.comp (hh.pull ix)) (hy.comp (hl.pull ix)) (hy.comp (ho.pull ix))
    (hy.comp (ha.pull ix)) (hy.comp (hN.pull ix)) hf

end IntervalSums.Machine.Single
