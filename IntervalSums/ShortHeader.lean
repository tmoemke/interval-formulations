/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalFamily
public import IntervalSums.PacketState

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Short headers relative to a physical reference cut

Store the two dyadic exponents, the signed root displacement in five
values, and the two membership cells relative to that root. The reference
can be anywhere in the source or a touching target. The tag records a
distance, a relative height in the interval from −2K to 2K, and one of
four orientations. No absolute root coordinate is stored.
-/
namespace IntervalSums.Upper.ShortHeader
open Finset Anchor Anchor.Subdivision Comparison.Pivot.Band
noncomputable section

abbrev Tag (m : ℕ) := Fin (Full.cap m) × Fin (4 * Full.cap m + 1) × Fin 4

def budget (m P : ℕ) := (P + Full.cap m + 10) * (m+1)

abbrev Code (n m P : ℕ) := Tag m ×
  (Fin (Packets.digits n) × Fin (Packets.digits n)) × Fin 5 ×
  Fin (2 ^ budget m P) × Fin (2 ^ budget m P)

/-- The absolute data compared when two occurrences share a header. -/
structure View (m : ℕ) where
  tag : Tag m
  own : ℕ
  common : ℕ
  origin : ℝ
  first : Cell
  last : Cell

variable {m n P : ℕ}

def View.physical (V : View m) (P : ℕ) : PhysicalHeader where
  d := localBits (D P V.tag.1)
  f := V.common
  c := ⟨V.origin,2^(V.common+1),by positivity⟩

def mesh (P : ℕ) (tag : Tag m) (g : ℝ) :=
  max 1 (g / (Full.resolution m tag.1 : ℝ) ^ D P tag.1)

theorem mesh_pos (P : ℕ) (tag : Tag m) (g : ℝ) : 0 < mesh P tag g :=
  zero_lt_one.trans_le (le_max_left ..)

def boundary (P : ℕ) (tag : Tag m) (g o v : ℝ) : Cell :=
  ⟨Grid.rounded o (mesh P tag g) v,mesh P tag g,(mesh_pos ..).le⟩

def absolute (P : ℕ) (tag : Tag m) (l r span : ℝ) : View m :=
  let g := Grid.width span
  let o := Grid.origin g l
  ⟨tag,Grid.exponent (r-l),Grid.exponent span,o,
    boundary P tag g o l,boundary P tag g o r⟩

def decode (w : Code n m P) (v : ℝ) : View m :=
  let g : ℝ := 2 ^ w.2.1.2.val
  let o := ((⌊v / g⌋₊ + w.2.2.1.val - 2 : ℕ) : ℝ) * g
  let u := mesh P w.1 g
  let cell (j : Fin (2 ^ budget m P)) : Cell :=
    ⟨o + j.val * u, u, (mesh_pos ..).le⟩
  ⟨w.1,w.2.1.1.val,w.2.1.2.val,o,cell w.2.2.2.1,cell w.2.2.2.2⟩

theorem exponent_bound {s : ℝ} (h : s ≤ 5 * n) :
    Grid.exponent s < Packets.digits n := by
  apply Nat.lt_succ_of_le
  apply Nat.find_min'
  exact h.trans (by exact_mod_cast (Nat.le_succ (5*n)).trans (Nat.le_pow_clog (by decide : 1 < 2) _))

private theorem within_two {u v g : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : 0 < g)
    (h : u - v ≤ 2*g) : ⌊u/g⌋₊ ≤ ⌊v/g⌋₊ + 2 := by
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (div_nonneg hu hg.le),div_lt_iff₀ hg]
  have hb := (Grid.origin_bounds hv hg).2
  unfold Grid.origin at hb
  push_cast
  linarith

theorem displacement {l v g : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) (hg : 0 < g)
    (h : |v-l| ≤ 2*g) :
    ∃ j : Fin 5, ⌊v/g⌋₊ + j.val - 2 = ⌊l/g⌋₊ := by
  have ha := within_two hv hl hg (abs_le.mp h).2
  have hb := within_two hl hv hg (by linarith [(abs_le.mp h).1])
  exact ⟨⟨⌊l/g⌋₊ + 2 - ⌊v/g⌋₊,by omega⟩,by simp only; omega⟩

theorem endpoint_bound (P : ℕ) (tag : Tag m) {l v g : ℝ}
    (hl : 0 ≤ l) (hv : l ≤ v) (hs : v-l ≤ g) (hg : 0 < g) :
    Grid.cell (Grid.origin g l) (mesh P tag g) v < 2 ^ budget m P := by
  let R := Full.resolution m tag.1 ^ D P tag.1
  have hp : 0 < R := by unfold R Full.resolution; positivity
  have hd : g / (R:ℝ) ≤ mesh P tag g := by
    unfold R
    rw [Nat.cast_pow]
    exact le_max_right ..
  have he : Grid.cell (Grid.origin g l) (mesh P tag g) v ≤
      Grid.cell (Grid.origin g l) (g / R) v :=
    Nat.floor_mono (div_le_div_of_nonneg_left
      (sub_nonneg.mpr ((Grid.origin_bounds hl hg).1.trans hv)) (by positivity) hd)
  apply (he.trans_lt (Grid.cell_lt hl hv hs hg hp)).trans_le
  unfold R Full.resolution
  rw [← pow_mul,mul_comm 2,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  have hk := tag.1.isLt
  have hb : D P tag.1 ≤ P + Full.cap m + 10 := by unfold D; omega
  have H := Nat.mul_le_mul (Nat.sub_le m (tag.1.val/2)) hb
  unfold budget
  rw [mul_add,mul_one,mul_comm _ m]
  omega

/-- Recover exactly the same endpoint cells and root at every legal reference. -/
theorem pack (P : ℕ) (tag : Tag m) {l r span v : ℝ}
    (hl : 0 ≤ l) (hr : l ≤ r) (hs : r-l ≤ span) (hn : span ≤ 5*n)
    (hv : 0 ≤ v) (hd : |v-l| ≤ 2 * Grid.width span) :
    ∃ w : Code n m P, decode w v = absolute P tag l r span := by
  let g := Grid.width span
  let o := Grid.origin g l
  let u := mesh P tag g
  have hg : 0 < g := Grid.width_pos _
  obtain ⟨j,hj⟩ := displacement hl hv hg hd
  have he := hs.trans (Grid.span_le_width span)
  let a : Fin (2 ^ budget m P) := ⟨Grid.cell o u l,endpoint_bound P tag hl le_rfl (by linarith) hg⟩
  let b : Fin (2 ^ budget m P) := ⟨Grid.cell o u r,endpoint_bound P tag hl hr he hg⟩
  let w : Code n m P := ⟨tag,⟨⟨_,exponent_bound (hs.trans hn)⟩,⟨_,exponent_bound hn⟩⟩,j,a,b⟩
  refine ⟨w,?_⟩
  unfold g Grid.width at hj
  simp only [decode,w,hj]
  rfl

theorem placed (P : ℕ) (tag : Tag m) {l r span : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) :
    (absolute P tag l r span).first.Contains l ∧ (absolute P tag l r span).last.Contains r := by
  have h := (Grid.origin_bounds hl (Grid.width_pos span)).1
  exact ⟨Grid.cell_bounds h (mesh_pos ..),Grid.cell_bounds (h.trans hr) (mesh_pos ..)⟩

theorem width_max (u v : ℝ) :
    Grid.width (max u v) = max (Grid.width u) (Grid.width v) := by
  have hm : Monotone Grid.width := by
    intro x y h
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    apply Nat.find_min'
    exact h.trans (Grid.span_le_width _)
  exact hm.map_max

/-- At the target, either facing endpoint may coincide with the source
boundary. This also covers a singleton interaction with identical blocks. -/
theorem pack_touching (P : ℕ) (tag : Tag m) {l r l' r' v : ℝ}
    (hl : 0 ≤ l) (hr : l ≤ r) (hn : r-l ≤ 5*n)
    (hl' : 0 ≤ l') (hv : l' ≤ v) (hv' : v ≤ r') (hn' : r'-l' ≤ 5*n)
    (touch : r = l' ∨ r' = l ∨ l = l') :
    ∃ w : Code n m P, decode w v = absolute P tag l r (max (r-l) (r'-l')) := by
  refine pack P tag hl hr (le_max_left ..) (max_le hn hn') (hl'.trans hv) ?_
  have h := Grid.span_le_width (max (r-l) (r'-l'))
  have ha := (le_max_left _ _).trans h
  have hb := (le_max_right _ _).trans h
  rcases touch with h|h|h <;> rw [abs_le] <;> constructor <;> linarith

/-- The recovered root is exactly the one used by a two-root subdivision.
No independent choice of root is required. -/
theorem witness (P : ℕ) (tag : Tag m) (B : Marks.Block) (T : ℕ → ℝ)
    (ht : Separated T) (hz : 0 ≤ T B.lo) {span : ℝ}
    (hg : T (B.hi+1) - T B.lo ≤ span) :
    let a := m - tag.1.val / 2
    let V := absolute P tag (T B.lo) (T (B.hi+1)) span
    Nonempty (Witness (coords B a T) (D P tag.1) a (V.physical P).d V.common
      (perfect a).size (Grid.width span) (V.physical P).c) := by
  intro a V
  let c := (V.physical P).c
  let z := coords B a T
  let s := range (perfect a).size
  have hw : (left c).width = 2^V.common := by simp [left,c,View.physical,pow_succ]
  obtain ⟨l,b,hl⟩ := build z (D P tag.1) a (V.physical P).d 0 (Grid.width span)
    (Lset s z c) (left c) hw
  obtain ⟨r,e,hr⟩ := build z (D P tag.1) a (V.physical P).d 0 (Grid.width span)
    (Rset s z c) (right c) hw
  refine ⟨⟨l,r,b,e,hl,hr,?_,rfl,rfl⟩⟩
  intro i _
  obtain ⟨h₁,h₂⟩ := Grid.origin_bounds hz (Grid.width_pos span)
  obtain ⟨ha,hb⟩ := B.mark_bounds (2^a) (i+1)
  refine ⟨h₁.trans (ht.strict.monotone ha),?_⟩
  change T (B.mark (2^a) (i+1)) < Grid.origin (Grid.width span) (T B.lo)
    + 2^(Grid.exponent span + 1)
  rw [pow_succ]
  have hs := hg.trans (Grid.span_le_width span)
  unfold Grid.width at hs h₂ ⊢
  linarith [ht.strict.monotone hb]

end
end IntervalSums.Upper.ShortHeader
