/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the lists of Theorem 7

The executable input uses integer weights. No event sequence or proof of
the input bounds enters the enumeration.
-/

namespace IntervalSums.CutTables
open CutLists

variable {I : Type} [Fintype I]

/-- The arithmetic of CutEntry.Data.decode without its input certificates. -/
def decode (h k : ℕ) (w lev start : I → ℕ) (cap : ℕ → ℕ)
    (j skip : ℕ) (rows : List (List CutCode.Row)) (i : I) : ℕ :=
  if start i ≤ j then
    CutCode.readCounter (2^h) (lev i)
      (CutMass.total w lev start k h (lev i) j)
      (CutMass.total w lev start k h (lev i) (start i))
      skip (cap (lev i)) rows
  else 0

/-- Each string gives a pair of rows, one from each orientation. -/
def tables (n h K k : ℕ) (w lev : I → ℕ) (cap : ℕ → ℕ)
    (a b : I → ℕ) (j : ℕ) : List (CutLists.Pair I) :=
  (CutCode.candidates k (Fintype.card I) h K).map fun rs =>
    (decode h k w lev (fun i => a i + 1) cap j 0 rs,
     decode h k w lev (fun i => n - b i + 1) cap (n-j) K rs)

theorem length_tables (n h K k : ℕ) (w lev : I → ℕ) (cap : ℕ → ℕ)
    (a b : I → ℕ) (j : ℕ) :
    (tables n h K k w lev cap a b j).length = 2^(2*K * CutCode.rankBits k (Fintype.card I) h) := by
  rw [tables, List.length_map, CutCode.length_candidates]

variable {k h K n : ℕ}

/-- The integer decoder is definitionally the list witness from Theorem 7. -/
theorem tables_spec [Nonempty I] (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {ρ : ℝ} (hk : 0 < k) (hρ : 24 * (1 / (k : ℝ)) * K ≤ ρ)
    (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ)
    (hl : ∀ i, lev i ≤ h) (hc : ∀ t ≤ h, 0 < cap t) (hK : ∀ t ≤ h, cap t ≤ K)
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n) :
    ListGuarantee n h (2*K * CutCode.rankBits k (Fintype.card I) h) ω ρ lev cap a b
      (tables n h K k (weights ω) lev cap a b) :=
  lists_at_precision_explicit ω hω hk hρ lev cap a b hl hc hK hab hbn

end IntervalSums.CutTables
