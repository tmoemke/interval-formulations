/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalDescriptor
public import IntervalSums.SourceRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical cells fit the comparison and row budgets

The exact integer bit count for the local refinement fits the seed range.
A cell subject to refinement contains at most D^4 marks. A larger coarse
leaf contributes singleton names. The row estimate also covers a source
with no selected marks.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Anchor.Subdivision
noncomputable section

theorem digits (P k : ℕ) : Anchor.localBits (Upper.D P k) + 10 ≤ Upper.U P k := by
  let d := Upper.D P k
  have hd : Anchor.localBits d ≤ d * (4*d) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [← pow_mul,pow_mul 2 d]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  have hu : (d+10)^3 ≤ (d+10)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  refine (Nat.add_le_add_right hd 10).trans (le_trans ?_ hu)
  nlinarith [Nat.zero_le (d^3)]

theorem marks (P k : ℕ) : (Upper.D P k)^4 ≤ Upper.U P k :=
  (Nat.pow_le_pow_left (Nat.le_add_right (Upper.D P k) 10) 4).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem pos_U (P k : ℕ) : 0 < Upper.U P k := by
  unfold Upper.U
  positivity

theorem LeafName.size_le {m f P k : ℕ} (u : LeafName m (Upper.D P k) f) :
    u.n ≤ Upper.U P k := by
  cases h : u.fine with
  | true => exact (u.small h).trans (marks P k)
  | false => rw [u.single h]; exact pos_U P k

/-- At zero budget both the retained set and the domain of probe records
are empty. This also applies to a nonphysical naming scheme. -/
theorem Cells.Naming.empty_rows {Z : Type} {m d a P k : ℕ} {G : Cells Z m d}
    (N : G.Naming (Upper.D P k)) (B : Upper.Allocation a) (x : Anchor.Search.Requests)
    (hs : B.selected = 0) : Subsingleton (N.Row B x) := by
  constructor
  rintro ⟨⟨K,hk⟩,u,r⟩ ⟨⟨J,hj⟩,v,y⟩
  have hK : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk.trans_eq hs))
  have hJ : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hj.trans_eq hs))
  subst K J
  have hu : u = v := by
    apply Subtype.ext
    funext i
    exact False.elim (by simpa [Anchor.Search.Requests.kept] using i.property)
  have hr : r = y := by
    apply Subtype.ext
    funext i
    have hi := i.1.2.isLt
    simp [walks,hs] at hi
  rw [hu,hr]

theorem physical_row_bound {a : ℕ} (B : Upper.Allocation a) (P k d f : ℕ) (c : Anchor.Cell) :
    Finite ((Witness.header a (Upper.D P k) d f c).Row B (perfect a)) ∧
    Nat.card ((Witness.header a (Upper.D P k) d f c).Row B (perfect a)) ≤
      2^(4*B.envelope P k) := by
  let N := Witness.header a (Upper.D P k) d f c
  rcases Nat.eq_zero_or_pos B.selected with hs|hs
  · letI := N.empty_rows B (perfect a) hs
    have h := Nat.card_le_card_of_injective (fun _ : N.Row B (perfect a) => ())
      (fun _ _ _ => Subsingleton.elim _ _)
    rw [Nat.card_unique (α := Unit)] at h
    exact ⟨Finite.of_subsingleton,h.trans Nat.one_le_two_pow⟩
  exact N.row_bound B (perfect_scale B hs)

end
end IntervalSums.Comparison.Pivot.Band
