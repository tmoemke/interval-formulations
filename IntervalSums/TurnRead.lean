/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DecoratedObserve
public import IntervalSums.BlockFold
public import IntervalSums.Turns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading recent turns at one cut by a sum of tuple costs

At the prescribed height the occupied blocks partition the cuts. The
block containing the cut contributes the requested function of its turns
exactly once. Inside the path for zero contributions there is no label,
so even a height-zero test is counted only on entering the leaf.
-/
namespace IntervalSums.TurnRead
open Finset Decorated Marks
noncomputable section

variable {B : Type} {K k n H h D : ℕ} {W : Rules B}

/-- The turn field may be accompanied by other annotations. -/
structure Carries (W : Rules B) (turn : B → Fin (2^k)) : Prop where
  root : ∀ b, W.root b → turn b = Turns.memory k 0
  next : ∀ {e l s u b x y}, W.node (e+1) l s u b x y →
    (∀ a, x = some a → turn a = Turns.descend (turn b) false) ∧
    (∀ a, y = some a → turn a = Turns.descend (turn b) true)

def localRead (turn : B → Fin (2^k)) (h t : ℕ) (g : Fin (2^K) → ℝ)
    (e l u : ℕ) (b : B) : ℝ :=
  if e = h ∧ l ≤ t ∧ t < u then g (Turns.memory K (turn b).val) else 0

def absolute (h t : ℕ) (g : Fin (2^K) → ℝ) (e j l u : ℕ) : ℝ :=
  if e = h ∧ l ≤ t ∧ t < u then g (Turns.memory K j) else 0

variable (turn : B → Fin (2^k)) (t : Fin (n+1)) (g : Fin (2^K) → ℝ)

private theorem local_eq (hk : K ≤ k) {j : ℕ} {b : B}
    (hb : turn b = Turns.memory k j) (h t e l u : ℕ) :
    localRead turn h t g e l u b = absolute h t g e j l u := by
  have he : Turns.memory K (turn b).val = Turns.memory K j := by
    rw [hb]
    exact Fin.ext (Turns.suffix hk _)
  rw [localRead,absolute,he]

private theorem fold (hw : Carries W turn) (hk : K ≤ k)
    {T : Tree} {e l u : ℕ} {x : Option B} {v : ℝ}
    (ht : ({W with price := localRead turn h t.val g} : Rules B).Annotated T e l u x v) :
    ∀ j, (∀ b, x = some b → turn b = Turns.memory k j) →
      v = T.blockFold (absolute h t.val g) e j l u := by
  unfold Tree.blockFold
  induction ht with
  | gap => exact fun _ _ => rfl
  | @leaf l u b lt ok =>
    intro j hj
    rw [Tree.foldWith,if_pos lt]
    exact local_eq turn g hk (hj b rfl) _ _ _ _ _
  | @node L R e l s u b x y v z lt ok _ _ ihL ihR =>
    intro j hj
    have hu := hw.next ok
    have he := hj b rfl
    change localRead turn h t.val g (e+1) l u b + (v+z) = _
    rw [Tree.foldWith,if_pos lt,local_eq turn g hk he,
      ihL (2*j) (fun c hc => by rw [hu.1 c hc,he,Turns.descend_eq]; rfl),
      ihR (2*j+1) (fun c hc => by rw [hu.2 c hc,he,Turns.descend_eq]; rfl)]
    rfl

theorem single (hh : h ≤ H+1) {T : Tree} (hs : T.Shape (H+1) 0 (n+1)) :
    T.blockFold (absolute h t.val g) (H+1) 0 0 (n+1) =
      g (Turns.memory K (T.decode (H+1) 0 t.val / 2^h)) := by
  let R : RankData n H :=
    ⟨fun i => T.decode (H+1) 0 i.val,fun _ j ij => (hs.valid 0).mono (Nat.zero_le _) ij j.isLt,
      fun i => by simpa using ((hs.valid 0).bounds.2 _ (Nat.zero_le _) i.isLt).2⟩
  rw [← R.sum_blockFold (hs.valid 0) (fun _ => rfl),
    sum_eq_single_of_mem h (mem_range.mpr (Nat.lt_succ_of_le hh))]
  · rw [sum_eq_single_of_mem (R.index h t) (R.index_mem h t)]
    · have ht := (R.mem_block (R.index_mem h t) t).mpr rfl
      exact if_pos ⟨rfl,ht.1,Nat.lt_succ_of_le ht.2⟩
    · intro i hi ne
      exact if_neg fun a => ne ((R.mem_block hi t).mp
        ⟨a.2.1,Nat.le_of_lt_succ a.2.2⟩).symm
  · intro j _ ne
    exact sum_eq_zero fun _ _ => if_neg fun a => ne a.1

variable {A S I Z : Type} {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}

def rank (z : Flow.Tree (Tuple P X δ H D W)) (t : Fin (n+1)) :=
  (Ordinary.erase (forget z)).decode (H+1) 0 t.val

/-- This tuple function is independent of the word and of the shift. -/
theorem read (hw : Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
    {z : Flow.Tree (Tuple P X δ H D W)} (hz : (grammar P X δ H D W).Accepted z) :
    z.total (observe (localRead turn h t.val g)) =
      g (Turns.memory K (rank z t / 2^h)) := by
  obtain ⟨b,hb,ht⟩ := observe_accepts (localRead turn h t.val g) hz
  exact (fold turn t g hw hk ht 0 (by
    intro c hc
    cases hc
    exact hw.root b hb)).trans (single t g hh ht.shape)

end
end IntervalSums.TurnRead
