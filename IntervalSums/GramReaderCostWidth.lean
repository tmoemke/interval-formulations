/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderCostFrame
public import IntervalSums.GramPriceSize
public import IntervalSums.GramParameters
public import IntervalSums.GramReadyProbe
public import IntervalSums.RationalBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Operand sizes for the reader loops

The query masses belong to the joint input extension, so their precision
is accounted for separately from the scales. In addition to the ordinary
solver's operand budget we allow for decoded roots, both endpoint checks,
refinements, and the lengths of local comparison words. All checks below
apply to rejected guesses as well as consistent ones.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Enumerate Upper Upper.NamedKey Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational
  Comparison.Pivot.Band Comparison.Pivot Comparison.Batch

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 65536

variable {B n H m M b c L v i z e f : ℕ}

def PowerBits (L : ℕ) : Gram.Parameters.Power → Prop
  | .finite u _ => Bits L u
  | _ => True

def extent (n i L m M : ℕ) :=
  Raw.endpointBits L i + Packets.digits n + ShortHeader.budget m M +
    Uniform.scale n m + 2 * Upper.U M (Full.cap m) + m + 32

def width (n i z H L b c m M : ℕ) :=
  Enumerate.Data.operand L n b i z c m H + 100 * (extent n i L m M)^2

theorem extent_le (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4)
    (hi : i ≤ B) (hL : L ≤ B) : Within B (extent n i L m M) 180 := by
  have hu := maxU_le h hM
  have ht := digits_le h
  have hs := scale_le h
  have hm := Within.one (Nat.lt_two_pow_self.le.trans h.marks)
  have hk := Within.one h.cap
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₂ := Within.one h.two
  have h₁₀ := Within.one (show 10 ≤ B by omega)
  have h₃₂ := Within.one (show 32 ≤ B by omega)
  have hᵢ := Within.one hi
  have hl := Within.one hL
  have he := (hl.add h.two h₂).add h.two
    (((hl.add h.two h₁).add h.two ((hᵢ.mul hl).add h.two h₁)).add h.two
      (((hᵢ.mul h₂).mul hl).add h.two h₁))
  have hw := ((hM.add h.two hk).add h.two h₁₀).mul (hm.add h.two h₁)
  have hx := ((he.add h.two ht).add h.two hw).add h.two hs
  exact Within.raise h.two (((hx.add h.two (h₂.mul hu)).add h.two hm).add h.two h₃₂) (by decide)

theorem width_le (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4)
    (hi : i ≤ B) (hz : z ≤ B) (hL : L ≤ B) (hb : b ≤ L) (hc : Within B c v)
    (hH : H ≤ Enumerate.Data.heightBits b i) (hm : m ≤ 20+b) :
    Within B (width n i z H L b c m M) (2*v+4000) := by
  have ho : Within B (Enumerate.Data.operand L n b i z c m H) (2*v+2048) := by
    have he := Enumerate.Data.operand_le hB h.length (hb.trans hL) hi hz hc hH hm
    exact le_trans (by unfold Enumerate.Data.operand; omega) he
  have he := extent_le h hB hM hi hL
  exact Within.raise h.two (ho.add h.two ((Within.one (show 100 ≤ B by omega)).mul (he.pow 2)))
    (by omega)

private theorem root_bits {y : ℚ} (hy : Bits b y) (f : ℕ) (j : Fin 5) :
    Bits (b + 2*f + 7) (FramePlan.root y f j.val).lo := by
  have hu := (hy.div (Bits.twoPow f)).floor
  have ht : ⌊y / 2^f⌋₊ + j.val - 2 ≤ 2^(b+(f+1)+3) := by
    rw [pow_add _ _ 3]
    have := Nat.two_pow_pos (b+(f+1))
    norm_num
    omega
  exact ((Bits.nat ht).mul (Bits.twoPow f)).mono (by omega)

private theorem cell_mesh (t : ShortHeader.Tag m) (M f : ℕ) :
    Bits (f+1+(ShortHeader.budget m M+1)) (ShortHeader.cellMesh M t f) := by
  have ht : (m - t.1.val/2) * Upper.D M t.1.val ≤ ShortHeader.budget m M := by
    unfold ShortHeader.budget Upper.D
    rw [Nat.mul_comm]
    have := t.1.isLt
    exact Nat.mul_le_mul (by omega) (by omega)
  have he : (Full.resolution m t.1 : ℚ)^Upper.D M t.1.val =
      (2:ℚ)^((m - t.1.val/2) * Upper.D M t.1.val) := by
    rw [Full.resolution,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  rw [ShortHeader.cellMesh,he]
  exact (Bits.one.mono (by omega)).larger ((Bits.twoPow f).div
    ((Bits.twoPow _).mono (Nat.succ_le_succ ht)))

theorem endpoint_bits {y : ℚ} (hy : Bits (Raw.endpointBits L i) y)
    (w : ShortHeader.Code n m M) (a : Bool) :
    Bits (4 * extent n i L m M) (ShortHeader.endpoint y w a) := by
  let j := if a then w.2.2.2.2 else w.2.2.2.1
  have hj := Bits.nat j.isLt.le
  have hr := root_bits hy w.2.1.2.val w.2.2.1
  exact (hr.add (hj.mul (cell_mesh w.1 M w.2.1.2.val))).mono (by
    have := w.2.1.2.isLt
    unfold extent
    omega)

/-- Precision at any reader leaf. The lower endpoint can be a displaced
root or a root recovered from two spans. -/
structure CellBits (e : ℕ) (x : Cell) : Prop where
  lower : Bits (3*e) x.lo
  width : Bits e x.width

theorem displaced {y : ℚ} (hy : Bits (Raw.endpointBits L i) y) (hf : f ≤ Packets.digits n)
    (j : Fin 5) : CellBits (extent n i L m M) (FramePlan.root y f j.val) :=
  ⟨(root_bits hy f j).mono (by unfold extent; omega),
    (Bits.twoPow (f+1)).mono (by unfold extent; omega)⟩

theorem absolute {y : ℚ} (hy : Bits (Raw.endpointBits L i) y) (hf : f ≤ Packets.digits n) :
    CellBits (extent n i L m M) (Raw.rootCell y f) :=
  ⟨(Raw.rootCell_bits hy f).1.mono (by unfold extent; omega),
    (Raw.rootCell_bits hy f).2.mono (by unfold extent; omega)⟩

private theorem refine_size (hf : f+2 ≤ e) :
    let l := 3*e + (e + 2*(f+1))*(f+1)
    let w := e + 2*(f+1) + (f+2)
    l + (3*e + l + w + 1 + w) ≤ 100 * e^2 ∧ 3*e + l + w ≤ 100 * e^2 := by
  have h := Nat.mul_le_mul (show e+2*(f+1) ≤ 3*e by omega) (show f+1 ≤ e by omega)
  have ht : 1 ≤ e := by omega
  dsimp only
  constructor <;> nlinarith [Nat.mul_le_mul_left e ht]

theorem CellBits.refinement {x : Cell} (hx : CellBits e x) {y : ℚ} (hy : Bits (3*e) y)
    (hf : f+2 ≤ e) (D : ℕ) (s : Finset ℕ) (p : List Bool) (hp : p.length ≤ f+1) :
    Bits (100*e^2) (refine (follow x p) (levels D (f+1-p.length) s) y) :=
  (refined_bits x hx.lower hx.width hy D f s p hp).mono (refine_size hf).1

theorem CellBits.address {x : Cell} (hx : CellBits e x) {y : ℚ} (hy : Bits (3*e) y)
    (hf : f+2 ≤ e) {k D : ℕ} (u : LeafName k D f) (d : ℕ) :
    Bits (100*e^2) ((y-(follow x u.path).lo)/((follow x u.path).width/2^(u.bits d))) :=
  (index_bits u x hx.lower hx.width hy d).1.mono (refine_size hf).2

theorem word_le (M : ℕ) (j : Fin (Full.cap m)) :
    ((Upper.D M j.val)^4)^(Upper.D M j.val) ≤ 2^(extent n i L m M) := by
  have ht := distance_le (M := M) j
  exact (word_power M j.val).trans (Nat.pow_le_pow_right (by decide) (by unfold extent; omega))

/-- A possibly inconsistent script is still drawn from the enumeration.
Every bit address it probes has room in the physical operand budget. -/
theorem probe_le {a D d s b₀ : ℕ} (j : Fin (Full.cap m)) (x : Cell)
    (u : Row a D d f x.real s b₀ (Upper.U M j.val))
    (l : Budget.Name (perfect a).size (walks s b₀) × Comparison.Slot
      (Comparison.steps (Upper.U M j.val)))
    (q : Comparison.Probe (Comparison.steps (Upper.U M j.val))) (y : Comparison.Reply)
    (h : u.2.2.val l = some (q,y)) : Comparison.index q ≤ extent n i L m M := by
  have ht := distance_le (M := M) j
  have hu : 1 < Upper.U M j.val := by
    have := Comparison.Pivot.Band.digits M j.val
    omega
  exact (probe_bound x u hu l q y h).trans (by unfold extent; omega)

end IntervalSums.Signed.Gram.ReaderCost
