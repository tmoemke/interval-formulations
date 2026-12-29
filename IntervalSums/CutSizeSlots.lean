/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutSizeLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing slots from the original arcs

Reserve one slot per step and one more per unit of the largest allowed
contribution at that step. This makes the cut map strictly increasing,
also at a step where all contributions vanish.
-/

namespace IntervalSums.CutSize
open Lower CutParameters CutLocal CutGraph CutPaths Mixed Finset

variable {V G Y C I D A E : Type} {n N : ℕ}

def slots (w : Fin n → ℕ) (k : ℕ) := k + ∑ j, if j.val < k then w j else 0

@[simp] theorem slots_zero (w : Fin n → ℕ) : slots w 0 = 0 := by simp [slots]

@[simp] theorem slots_last (w : Fin n → ℕ) : slots w n = n + ∑ j, w j := by
  simp [slots]

theorem slots_increasing (w : Fin n → ℕ) : StrictMono (slots w) := by
  intro i j hij
  refine Nat.add_lt_add_of_lt_of_le hij (sum_le_sum fun k _ => ?_)
  split_ifs with h h' <;> omega

theorem slots_step (w : Fin n → ℕ) (j : Fin n) :
    slots w (j.val+1) = slots w j.val + 1 + w j := by
  have he (k : Fin n) : (if k.val < j.val+1 then w k else 0) =
      (if k.val < j.val then w k else 0) + (if k = j then w k else 0) := by
    split_ifs <;> omega
  unfold slots
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  omega

variable [Fintype G] [Fintype C]
  (X : CutParameters.Data Y C I D A n) {ε : ℝ} (P : Base (X.build ε) V G)

noncomputable section
open Classical

/-- Arcs that never occur at a given step need no contribution bound there.
Here availability is exactly the allowed-arc table at the step. -/
def largest (j : Fin n) : ℕ :=
  univ.sup fun a => if P.graph.allowed j.succ a then univ.sup (P.inc j a) else 0

theorem inc_le (j : Fin n) (y : Y) (c : C) :
    P.inc j (P.arc y j.succ) c ≤ largest X P j := by
  have ha := ((P.legal (P.arc y)).mpr ⟨y,rfl⟩).2.1 j.succ
  refine le_trans ?_ (le_sup (s := univ) (f := fun a =>
      if P.graph.allowed j.succ a then univ.sup (P.inc j a) else 0) (mem_univ (P.arc y j.succ)))
  simp only [if_pos ha]
  exact le_sup (f := P.inc j (P.arc y j.succ)) (mem_univ c)

/-- Replace any auxiliary slot bound, retaining the actual prefixes. -/
def packed : CutParameters.Data Y C I D A n :=
  { X with
    g := slots (largest X P)
    hg := slots_increasing _
    hg0 := slots_zero _
    size := by
      intro y c i hi
      let j : Fin n := ⟨i,hi⟩
      change X.R y c (j.val+1) - X.R y c j.val ≤
        slots (largest X P) (j.val+1) - slots (largest X P) j.val
      have hh : X.R y c (j.val+1) = X.R y c j.val + P.inc j (P.arc y j.succ) c :=
        P.step y c j
      rw [slots_step, hh]
      have := inc_le X P j y c
      omega }

def packedGraph : Base ((packed X P).build ε) V G where
  graph := P.graph
  arc := P.arc
  legal := P.legal
  inc := P.inc
  step := P.step


variable [Fintype V] [Fintype I] [Fintype D]

/-- Positions, states, arc labels, queries and addresses, then the
dimension and sum of the largest allowed increments. Additional input
tables may be charged by increasing N. -/
def inputSize :=
  n + Fintype.card V + Fintype.card G + Fintype.card I + Fintype.card D +
    Fintype.card C + ∑ j, largest X P j

theorem packed_size (hN : inputSize X P ≤ N) : (packed X P).g n ≤ N := by
  change slots (largest X P) n ≤ N
  rw [slots_last]
  unfold inputSize at hN
  omega

variable [DecidableEq V] [DecidableEq C] [Fintype Y]
  [Nonempty C] [Nonempty I] [AddCommGroup E] [Module ℝ E]

/-- The row bound applies at N₊, even if the original data were
specified using a larger auxiliary slot map. -/
theorem counts (label : D → G → A) (ha : ReadsArc (X.build ε) P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    {μ : I → ℝ} (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Exponent)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hN : inputSize X P ≤ N) :
    Formulation (packed X P) (packedGraph X P) label e orig N μ p
      (factor N (Fintype.card C) p (1/ε)) := by
  have hd := Fintype.card_pos (α := C)
  have hm := Fintype.card_pos (α := I)
  have hu := packed_size X P hN
  unfold inputSize at hN
  exact formulation (N := N) (packed X P) (packedGraph X P) label e orig ha he hμ hs p hε h1 (by omega) hu (by omega)
    (by omega) (by omega)

end
end IntervalSums.CutSize
