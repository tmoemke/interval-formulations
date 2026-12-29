/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ExpandedHeader
public import IntervalSums.ExpandedRaw
public import IntervalSums.SourceSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An independent short header for every physical position

A fixed number of simultaneous layers allows quadratically many header
slots per distance. The seed cost is unchanged. The proof uses the
binary logarithm of the number of physical exponents, rounded up in
the short code, before paying for the copies.
-/
namespace IntervalSums.Upper.NamedKey
open Finset Classical Mixed Lower
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem combined_expanded (c : ℕ) {n N m P : ℕ} (hn : 2 ≤ n) (hN : n ≤ N)
    (hp : (P:ℝ)^2 ≤ 9 * (2:ℝ)^m) :
    (Nat.card (Family n m P (c*(m+1)^2)) : ℝ) ≤
      (2:ℝ)^(((10000*c+(c+100)*8+104:ℕ):ℝ)*(logTwo N + overhead P m 6)) := by
  rw [Nat.card_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,add_mul,
    Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul ?_ (allowance hn hN m P 6) (by positivity) (by positivity)
  rw [Nat.card_prod,Nat.cast_mul,Nat.cast_add,add_mul,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (ShortHeader.expanded c hn hN hp) (RawKey.expanded c hn hN)
    (by positivity) (by positivity)

theorem size_expanded (a c e : ℕ) : IndexBound a e (fun m => c*(m+1)^2) := by
  obtain ⟨C,hC⟩ := physical_size a 6 (10000*c+(c+100)*8+104) e
  refine ⟨C,?_⟩
  intro p n N Q hn hN hQ h
  have hp := (small_moment hQ h).trans (mul_le_mul_of_nonneg_left (cover a hQ) (by norm_num))
  exact hC p n N Q hn hN hQ h _ (combined_expanded c hn hN hp)

theorem catalogue_expanded (a c e : ℕ) : CatalogueBound a e (fun m => c*(m+1)^2) :=
  catalogue_size_of_bound (size_expanded a c e)

theorem Layout.size_expanded (a c e : ℕ) : Layout.Bound a e (fun m => c*(m+1)^2) :=
  Layout.size_of_bound (catalogue_expanded a c e)

namespace GridFit.Size

theorem expanded_inequalities (a c e : ℕ) : ProgramBound a e (fun m => c*(m+1)^2) :=
  inequalities_of_bound (Layout.size_expanded a c e)

/-- One short code for each site of each layer at every distance. -/
theorem all_positions (a e : ℕ) : ProgramBound a e (fun m => (4*e)*(m+1)^2) :=
  expanded_inequalities a (4*e) e

end GridFit.Size
end
end IntervalSums.Upper.NamedKey
