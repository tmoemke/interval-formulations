/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateRankBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Temporary rational values in grids and penalty sums
-/
namespace IntervalSums.Enumerate
open Protocol Packets Finset

variable {b n m k z H : ℕ}

theorem lookup_steps {T : ℕ → ℚ} (hn : n ≤ 2^b)
    (hT : ∀ t ≤ n+1, Bits (coordBits b z) (T t)) {l t : ℕ} (hl : l ≤ n+1)
    (ht : t ≤ n+1) (hk : k < Full.cap m) (u : Header n) {s j : ℕ}
    (hu : headerName T l u = some (s,j)) :
    let g := (2:ℚ)^s
    let B := gridBits b z m
    Bits B (T l/g) ∧ Bits B (j*g) ∧ Bits B (T t - j*g) ∧
    Bits B (g/precision m k) ∧ Bits B ((T t - j*g)/(g/precision m k)) := by
  intro g B
  obtain ⟨hs,hj⟩ := name_bounds (m:=m) hn hT hl u hu
  have hg := (Bits.twoPow s).mono hs
  have hw := (Bits.nat hj).mul hg
  have hp := hg.div (Bits.nat (precision_le hk))
  have hd := (hT t ht).sub hw
  refine ⟨((hT l hl).div hg).mono ?_,hw.mono ?_,hd.mono ?_,hp.mono ?_,(hd.div hp).mono ?_⟩
  all_goals unfold B gridBits gridBase; omega

theorem probe_steps {T : ℕ → ℚ} (hT : ∀ t ≤ n+1, Bits (coordBits b z) (T t))
    {l r t : ℕ} (hl : l ≤ n+1) (hr : r ≤ n) (ht : t ≤ n+1)
    (hk : k < Full.cap m) {v : ℕ} (hv : v ≤ 2^(resolutionBits m+1)) :
    let a := T (r+1) - T l
    let g := (2:ℚ)^dyadic a
    let B := gridBits b z m
    let x := (⌊T l/g⌋₊:ℚ)*g
    let y := v*(g/precision m k)
    Bits B a ∧ Bits B g ∧ Bits B (T l/g) ∧ Bits B x ∧ Bits B y ∧
    Products (B+B) x y ∧ Products (B+B) (x+y) (T t) := by
  intro a g B x y
  have ha := (hT (r+1) (by omega)).sub (hT l hl)
  have hg : Bits (gridBase b z m) g :=
    (Bits.twoPow _).mono (by
      have hd : dyadic a ≤ coordBits b z + coordBits b z := ha.clog
      unfold gridBase
      omega)
  have hh := (hT l hl).div hg
  have hx : Bits B x := ((Bits.nat hh.floor).mul hg).mono (by unfold B gridBits gridBase; omega)
  have hy : Bits B y := ((Bits.nat hv).mul (hg.div (Bits.nat (precision_le hk)))).mono
    (by unfold B gridBits gridBase; omega)
  have hs : Bits B (x+y) := test_bits hT hl hr hk hv
  refine ⟨ha.mono ?_,hg.mono ?_,hh.mono ?_,hx,hy,hx.products hy,hs.products ((hT t ht).mono ?_)⟩
  all_goals unfold B gridBits gridBase; omega

theorem partial_directional (m H h K r : ℕ) (dir : Bool)
    {s : Finset ℕ} (hs : s ⊆ range K) :
    Bits (PriceData.directionalBits m K)
      (∑ i ∈ s, if Shift.Records H h K r dir (i+1) then (2:ℚ)^((i+1)/2) / 2^m else 0) := by
  apply Bits.mono (Bits.partialSum (b:=K+1+(m+1)) ?_ hs)
  · rw [card_range]; exact le_rfl
  intro i hi
  split
  · have := mem_range.mp hi
    exact ((Bits.twoPow _).mono (by omega : (i+1)/2+1 ≤ K+1)).div (Bits.twoPow m)
  exact Bits.zero.mono (by omega)

theorem partial_coord {Z : Type} [Fintype Z] (hn : n ≤ 2^b)
    {v : Z → ℚ} (hv : ∀ a, Bits b (v a)) (s : Finset Z) (u : Finset (Fin 3))
    (p : Fin 3 → Finset Z) :
    let a := (∑ i ∈ s, |v i|)
    let r := (∑ i ∈ u, ∑ z ∈ p i, |v z|)
    let B := coordBits b (Fintype.card Z)
    Bits B a ∧ Bits B (n/a) ∧ Bits B r ∧ Bits B (n/a*r) := by
  intro a r B
  have hp (s : Finset Z) : Bits (Fintype.card Z*b+1) (∑ i ∈ s, |v i|) := by
    simpa only [card_univ] using
      Bits.partialSum (f:=fun i => |v i|) (fun i _ => (hv i).absolute) (subset_univ s)
  have he := (Bits.nat hn).div (hp s)
  have hr := Bits.partialSum (f:=fun i => ∑ z ∈ p i, |v z|) (fun i _ => hp (p i)) (subset_univ u)
  rw [card_univ,Fintype.card_fin] at hr
  refine ⟨(hp s).mono ?_,he.mono ?_,hr.mono ?_,(he.mul hr).mono ?_⟩
  all_goals unfold B coordBits; omega

end IntervalSums.Enumerate
