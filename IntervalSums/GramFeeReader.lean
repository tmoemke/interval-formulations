/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalCert
public import IntervalSums.GramTestOps
public import IntervalSums.GramSlack
public import IntervalSums.PacketSignedTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational activation and size of the two fee tests

The height, orientation and two endpoint cells determine activation.
In particular, the selector is computed without access to the sampled
rank vector or a prior assumption that the site is realized.
-/
namespace IntervalSums.Signed.Gram.Incidence
open Finset Flow Flow.TreeGram.Automaton Decorated
  TurnRead.Physical TurnRead.Physical.Direct Upper Upper.NamedKey.ExpandedPositions

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (m M : ℕ) (T : ℕ → ℕ → ℚ)
    (level : I → ℕ) (endpt : I × Bool → ℕ)

/- Every field has a finite decidable equality. -/
deriving instance DecidableEq for Site

def activated (j : I × Bool) (G : Site n H m) : Bool :=
  decide (level j.1 = G.h.val ∧ (G.dir = none ∨ G.dir = some j.2)) &&
    Raw.certAt (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      G.d M (endpt j)

variable [Fintype I] (L : Heights n I H) (hT : ∀ h i, (T h i : ℝ) = L.T h i)
    (hl : ∀ i, level i = L.levels.height i) (he : ∀ j, endpt j = L.anchor j)

include hT in
theorem certAt_cells (G : Site n H m) (x : ℕ) :
    Raw.certAt (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      G.d M x = true ↔
      Anchor.Certified (L.T G.h.val) (G.cells L M).1 (G.cells L M).2 x := by
  have ho (y : ℚ) (f : ℕ) :
      ((Raw.rootCell y f).lo:ℝ) = Grid.origin (2^f) y :=
    congrArg Anchor.Cell.lo (Raw.rootCell_eq y f)
  have hd : Raw.rootDepth (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      = Grid.exponent (G.span L) := by
    rw [Raw.rootDepth,Enumerate.dyadic_eq]
    simp [Site.span,hT]
  unfold Raw.certAt
  dsimp only
  rw [decide_eq_true_eq,← Rat.cast_le (K:=ℝ),← Rat.cast_lt (K:=ℝ),
    Rat.cast_add,Raw.boundary_eq,Raw.boundary_eq,ho,Raw.mesh_eq,hd,hT,hT,hT,hT]
  rfl

include hT hl he in
theorem activated_iff (j : I × Bool) (G : Site n H m) :
    activated m M T level endpt j G ↔ (G.policy L M (fun _ => 1)).α j ≠ 0 := by
  classical
  rw [activated,Bool.and_eq_true,decide_eq_true_eq,he,hl,certAt_cells m M T L hT]
  simp [Site.policy,Heights.policy_weight,Heights.certifiedWeight,Heights.eligibleAt,and_assoc]

variable (cut : Z → Fin (n+1)) (h : Z → ℕ)

def feeTest (j : (I × Bool) ⊕ Z) : Test (Decor P X δ H E (TurnRead.rules k)) :=
  slack id (activated m M T level endpt) cut h j

theorem site_card (n H m : ℕ) :
    Fintype.card (Site n H m) = (H+1) * 3 * Full.cap m * (n+1)^4 := by
  let e : Site n H m ≃ Fin (H+1) × Option Bool × Fin (Full.cap m) × Span n × Span n :=
    ⟨fun G => (G.h,G.dir,G.d,(G.lo,G.hi),G.left,G.right),
     fun s => ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1.1,s.2.2.2.1.2,s.2.2.2.2.1,s.2.2.2.2.2⟩,
     fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Span,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_option]
  ring

omit [Fintype I] in
theorem feeTest_states (j : (I × Bool) ⊕ Z) :
    (feeTest (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      m M T level endpt cut h j).states ≤
        2 + 8 * ((H+1) * 3 * Full.cap m * (n+1)^4) := by
  cases j with
  | inl j =>
    change Fintype.card (Unit ⊕ Many n H m) ≤ _
    simp only [Many,Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma,Fintype.card_prod,
      Fintype.card_bool,sum_const,card_univ,smul_eq_mul,site_card]
    omega
  | inr z =>
    change Fintype.card Bool ≤ _
    rw [Fintype.card_bool]
    omega

variable {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) (D : Heights n I V.H)

theorem feeTest_value (ht : ∀ h i, (T h i : ℝ) = D.T h i)
    (hl' : ∀ i, level i = D.levels.height i) (he' : ∀ j, endpt j = D.anchor j)
    (hc : ∀ z, cut z = Address.cut (P.addr z))
    (hh : ∀ z, h z = RankData.level P (Scale.levels P V) z)
    (hk : Full.cap m ≤ k) {x : Flow.Tree (TurnRead.Choice P V k)}
    (hx : (TurnRead.base P V k).Accepted x)
    {R : RankData n V.H} (hr : ∀ i, TurnRead.rank x i = R.r i) (j : (I × Bool) ⊕ Z) :
    ((feeTest m M T level endpt cut h j).eval x : ℝ) = feeRow P V D M m R j := by
  rw [funext hc,funext hh]
  exact slack_value D M _ (activated_iff m M T level endpt D ht hl' he') hk hx hr j

end IntervalSums.Signed.Gram.Incidence
