/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSizeCounts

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

variable {m n L N a : ℕ}

private theorem tag_count (n m : ℕ) :
    Nat.card (Tag n m) = 9 * (2^Full.cap m) * (2^m)^3 * (n+1)^6 := by
  simp only [Tag, Span, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card,
    Fintype.card_bool,Fintype.card_option]
  ring

private theorem site_count (n L m : ℕ) :
    Nat.card (Site n L m) ≤ (L+1) * 3 * Full.cap m * (n+1)^4 := by
  let f : Site n L m → Fin (L+1) × Option Bool × Fin (Full.cap m) × Span n × Span n :=
    fun G => (G.h,G.dir,G.d,(G.lo,G.hi),G.left,G.right)
  have hf : Function.Injective f := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ he
    simpa [f,and_assoc] using he
  apply (Nat.card_le_card_of_injective f hf).trans_eq
  simp only [Span, Nat.card_prod, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card,
    Fintype.card_bool,Fintype.card_option]
  ring

private theorem cap_count (hN : 32 ≤ N) (hm : 2^m ≤ N^(a+2)) :
    2^Full.cap m ≤ N^(2*(a+2)+1) := by
  rw [Full.cap,Nat.mul_comm 2 (m+1),pow_mul,pow_succ 2 m,
    pow_succ N,Nat.mul_comm 2 (a+2),pow_mul,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hm _) (by omega)


private theorem outside (hN : 32 ≤ N) (hn : n+2 ≤ N) (hL : L+2 ≤ N^5)
    (hm : 2^m ≤ N^(a+2)) :
    (N * Nat.card (Tag n m) + Nat.card (Site n L m)) * 16 ≤ N^(6*(a+2)+10) := by
  have hc := cap_count hN hm
  have ht : N * Nat.card (Tag n m) ≤ 9 * N^(6*(a+2)+8) := by
    rw [tag_count]
    calc
      _ ≤ N * (9 * N^(2*(a+2)+1) * (N^(a+2))^3 * N^6) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc)
          (Nat.pow_le_pow_left hm _)) (Nat.pow_le_pow_left (by omega) _))
      _ = 9 * N^(1 + (2*(a+2)+1) + (a+2)*3 + 6) := by
        rw [pow_add N (1 + (2*(a+2)+1) + (a+2)*3) 6, pow_add N (1 + (2*(a+2)+1)) ((a+2)*3),
          pow_add N 1 (2*(a+2)+1), pow_mul N (a+2) 3]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : Nat.card (Site n L m) ≤ 3 * N^(6*(a+2)+8) := by
    calc
      _ ≤ _ := site_count n L m
      _ ≤ N^5 * 3 * N^(2*(a+2)+1) * N^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
          (Nat.lt_two_pow_self.le.trans hc)) (Nat.pow_le_pow_left (by omega) _)
      _ = 3 * N^(5 + (2*(a+2)+1) + 4) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

  have h₂ : 192 ≤ N^2 := (by decide : 192 ≤ 32^2).trans (Nat.pow_le_pow_left hN _)
  apply (Nat.mul_le_mul_right _ (Nat.add_le_add ht hs)).trans
  rw [show 6*(a+2)+10 = (6*(a+2)+8)+2 by rfl, pow_add N (6*(a+2)+8) 2]
  apply le_trans _ (Nat.mul_le_mul_left _ h₂)
  exact le_of_eq (by ring)

private theorem combine {z t u C : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (ht : (z*t+u)*16 ≤ N^(6*(a+2)+10)) :
    z * (t * (16 * (R*(N:ℝ)^C))) + u * (16 * (R*(N:ℝ)^C)) ≤
      R * (N:ℝ)^(C + 6*(a+2) + 10) := by
  have hh := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr ht)
    (by positivity : 0 ≤ R * (N:ℝ)^C)
  push_cast at hh
  rw [add_assoc C, pow_add _ C]
  apply le_trans _ (hh.trans_eq ?_)
  · exact le_of_eq (by ring)
  · ring

set_option maxHeartbeats 600000 in
/-- The extra direct observations and source records fit the same scale as
the original catalogue. Neither alphabet involves the objective vector. -/
theorem size (a : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool),
      32 ≤ N → 2 ≤ n → n+2 ≤ N → Fintype.card I ≤ N → Fintype.card Z ≤ N →
      0 < ε → 1/ε ≤ N → 1 ≤ Q → Q ≤ N → beta p n Q ≤ Real.sqrt Q →
      (Nat.card (Column (height a Q) (moment p n Q) P V μ hμ weighted) : ℝ) +
        Nat.card (SiteColumns (height a Q) (moment p n Q) (heights P V μ hμ weighted)) ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^(C + 6*(a+2) + 10) := by
  obtain ⟨C,hC⟩ := NamedKey.catalogue_size a 1 4
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ P V μ hμ weighted hN hn hn' hi hz he hε hQ hQN hβ
  let W := (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C
  have hc (H : PhysicalHeader) :
      (Nat.card (RawCatalogue n (height a Q) (moment p n Q) H) : ℝ)^4 ≤ W :=
    hC p n N Q hn (by omega) hQ hβ (fun _ => family _) (fun _ => allHeaders _ H)
  have hm := Size.grid (a := a) (by omega : 2 ≤ N) hQ hQN
  have hL := Size.depth V hN hn' hi he hε
  have hout := outside hN hn' hL hm
  have hZ : Nat.card Z ≤ N := by simpa [Nat.card_eq_fintype_card] using hz
  have ht := Nat.le_trans (Nat.mul_le_mul_right 16
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hZ) _)) hout
  have h₁ := column_size hc P V μ hμ weighted (by omega)
  have h₂ := sites_size hc (by omega) (heights P V μ hμ weighted)
  apply (add_le_add h₁ h₂).trans
  exact combine (by positivity) ht

end IntervalSums.TurnRead.Physical.Direct
