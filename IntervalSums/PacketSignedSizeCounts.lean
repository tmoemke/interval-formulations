/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSizeRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

noncomputable section

open Classical Finset
namespace IntervalSums.TurnRead.Physical.Direct
open Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
open RankData Mixed Lower Comparison.Pivot.Band
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
open Anchor.Subdivision

variable {m n M L : ℕ} {S A I Z : Type} [Fintype I]

private theorem span_le (X : Heights n I L) (hn : 0 < n) (h : ℕ)
    (u v : Fin (n+1)) :
    X.T h (v.val+1) - X.T h u.val ≤ 5 * n := by
  have hm := (X.separated h).strict.monotone
  have h₀ := hm (Nat.zero_le u.val)
  rw [X.start] at h₀
  exact (sub_le_self _ h₀).trans ((hm v.isLt).trans (X.stop h hn))

private theorem sum_bound {J : Type} [Fintype J] {B : J → Type} [∀ j, Finite (B j)]
    {W : ℝ} (h : ∀ j, (Nat.card (B j) : ℝ) ≤ W) :
    (Nat.card (Σ j, B j) : ℝ) ≤ Nat.card J * W := by
  rw [Nat.card_sigma,Nat.cast_sum]
  simpa only [nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card] using
    sum_le_card_nsmul univ (fun j => (Nat.card (B j) : ℝ)) W (fun j _ => h j)

private theorem pair_bound {s u v W : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : (s*u)^2 ≤ W) (hv' : (s*v)^2 ≤ W) :
    s*(u*v) ≤ W := by
  have hs' : 0 ≤ s := zero_le_one.trans hs
  calc
    _ ≤ s * (s*(u*v)) := le_mul_of_one_le_left (by positivity) hs
    _ = (s*u)*(s*v) := by ring
    _ ≤ W := by nlinarith [sq_nonneg (s*u-s*v)]

variable {W : ℝ} (hc : ∀ H, (Nat.card (RawCatalogue n m M H) : ℝ)^4 ≤ W)
include hc


omit hc in
private theorem fourth {s r b : ℕ} (h : s*r ≤ 4*b^2)
    (hw : (b:ℝ)^4 ≤ W) : ((s:ℝ)*r)^2 ≤ 16 * W := by
  have he := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at he
  exact (pow_le_pow_left₀ (by positivity) he 2).trans
    ((le_of_eq (by ring : ((4:ℝ)*b^2)^2 = 16*b^4)).trans
      (mul_le_mul_of_nonneg_left hw (by norm_num)))

private theorem stage_size (d : Fin (Full.cap m)) (H : PhysicalHeader)
    (hd : H.d = Anchor.localBits (D M d.val)) (hf : H.f < Packets.digits n) :
    ((Nat.card (PhysicalSeeds m M) : ℝ) * Nat.card (Origin.RawColumns d M H))^2 ≤
      16 * W := by
  exact fourth (rows_size d H hd hf) (hc H)

variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (hn : 0 < n)

include hn
set_option maxHeartbeats 600000 in
private theorem pair_size (z : Z) (τ : Tag n m) :
    (Nat.card (PhysicalSeeds m M) : ℝ) * Nat.card (PairRows M P V μ hμ weighted z τ) ≤
      16 * W := by
  have ht (b : Bool) :=
    stage_size hc (offset P V z b τ) (header M P V μ hμ weighted z b τ) rfl
      (ShortHeader.exponent_bound (max_le
        (span_le (heights P V μ hμ weighted) hn _ _ _)
        (span_le (heights P V μ hμ weighted) hn _ _ _)))
  unfold PairRows
  rw [Nat.card_pi (α := Bool),Fintype.prod_bool,Nat.cast_mul]
  apply pair_bound _ (by positivity) (by positivity) (ht true) (ht false)
  exact_mod_cast (show 1 ≤ Nat.card (PhysicalSeeds m M) from Nat.card_pos)


set_option maxHeartbeats 600000 in
theorem column_size [Fintype Z] :
    (Nat.card (Column m M P V μ hμ weighted) : ℝ) ≤
      Nat.card Z * (Nat.card (Tag n m) * (16 * W : ℝ)) := by
  apply sum_bound
  intro z
  rw [Nat.card_prod,Nat.cast_mul,Nat.card_sigma,Nat.cast_sum,mul_sum]
  simpa only [nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card] using
    sum_le_card_nsmul univ
      (fun τ : Tag n m => (Nat.card (PhysicalSeeds m M) : ℝ) *
        Nat.card (PairRows M P V μ hμ weighted z τ))
      (16 * W) (fun τ _ => pair_size hc P V μ hμ weighted hn z τ)

set_option maxHeartbeats 600000 in
theorem sites_size (X : Heights n I L) :
    (Nat.card (SiteColumns m M X) : ℝ) ≤ Nat.card (Site n L m) * (16 * W : ℝ) := by
  apply sum_bound
  intro G
  let f : G.Stage M → PhysicalSeeds m M := fun y =>
    Function.update (Classical.choice inferInstance : PhysicalSeeds m M) G.d y
  have hf : Function.Injective f := by
    intro x y he
    simpa only [f, Function.update_self] using congrFun he G.d
  have h₀ := stage_size hc G.d (G.Header X M) rfl
    (ShortHeader.exponent_bound (max_le
      (span_le X hn _ _ _) (span_le X hn _ _ _)))
  rw [Nat.card_prod]
  apply le_trans _ h₀
  rw [← Nat.cast_mul,← Nat.cast_pow,Nat.cast_le]
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective f hf)).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)

end IntervalSums.TurnRead.Physical.Direct
