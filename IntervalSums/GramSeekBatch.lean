/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSeekNeighbor
public import IntervalSums.GramAbove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical row tests for neighboring blocks
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated Comparison.Pivot.Band.MarkRoute

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ) (right : Bool)

local notation "T" => Decor P X δ H E (TurnRead.rules k)

variable {J : Type} (s : Finset J) (d i : J → ℕ) (f : J → ℕ → ℚ)

def nearBatch : Automaton T SeekState :=
  seek right (onSide t h right)
    (fun v => ∏ j ∈ s, terminal h (threshold h (d j) (i j)) (f j) v)

theorem nearBatch_bits (hf : ∀ j ∈ s, ∀ b, Bit (f j b)) :
    Bits (nearBatch (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      t h right s d i f) := by
  apply seek_bits
  intro v
  apply Bit.prod
  intro j hj
  unfold terminal
  split
  · exact hf j hj _
  exact Bit.one

variable {x : Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

include hx hr in
theorem nearBatch_value {b : ℕ} (hb : b ∈ R.occupied h)
    (hu : if right then R.index h t + 1 = b else b + 1 = R.index h t)
    (hd : ∀ j ∈ s, d j ≤ k) (hi : ∀ j ∈ s, i j ≤ 2^(d j)) :
    (nearBatch t h right s d i f).value x =
      ∏ j ∈ s, f j ((R.block h b).mark (2^(d j)) (i j)) := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  have hh : h ≤ H+1 := by
    by_contra! h'
    rw [R.index_above h'.le t,R.index_above h'.le u] at hu
    split at hu <;> contradiction
  obtain ⟨y,hy,he,ht⟩ := neighbor_found t h right hx hr hh u hu
  rw [nearBatch,seek_value,he,Option.map_some,Option.getD_some,
    subproduct_prod y s (fun j => terminal h (threshold h (d j) (i j)) (f j))]
  exact prod_congr rfl fun j hj => terminal_at u h hx hr hy ht (hd j hj) (hi j hj) (f j)

end IntervalSums.Flow.TreeGram.Automaton

namespace IntervalSums.Anchor.Subdivision.Slice.Row
open Classical Finset Signed.Gram Flow.TreeGram.Automaton Comparison.Pivot.Band
variable {a D d f s b U : ℕ} {c : Cell} (u : Row a D d f c s b U)

theorem seek_states_le (F : Comparison.Pivot.Scale (perfect a) (perfect a).size a b s) :
    Fintype.card (Σ _ : u.Lists, SeekState) ≤ 2 ^ (4*Comparison.Pivot.walks s b) := by
  have he : (perfect a).size+1 ≤ s * 2^b := by
    rw [perfect_size,Nat.sub_add_cancel (Nat.two_pow_pos a)]
    exact F.enough
  have hs : u.sites.card ≤ 4 * (s*(b+2)) :=
    u.sites_bound.trans (Nat.mul_le_mul_left _
      ((perfect a).kept_bound u.1.val F.height u.1.property F.pos F.enough))
  have hc : Fintype.card SeekState = 4 := by simp [SeekState]
  simp only [Fintype.card_sigma,hc,sum_const,card_univ,smul_eq_mul]
  apply (Nat.mul_le_mul (ListCode.card_le u.sites.card he) (by decide : 4 ≤ 2^2)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Comparison.Pivot.walks
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hs s)
    (Nat.mul_le_mul_left b hs)) 2).trans
  nlinarith [F.pos, Nat.zero_le (b*s)]


end IntervalSums.Anchor.Subdivision.Slice.Row

namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Signed.Gram Flow.TreeGram.Automaton Decorated Comparison.Pivot.Band Anchor.Subdivision
noncomputable section

variable {m P n H E k : ℕ} {Ω S A I Z : Type} {j : Fin (Full.cap m)}
    {Y : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} (A₀ : Origin P Ω j)
    (x : Ω → Flow.Tree (Decor Y X δ H E (TurnRead.rules k))) (g : Ω → Prop)
    (R : Ω → RankData n H)
    (hx : ∀ ω, g ω → (grammar Y X δ H E (TurnRead.rules k)).Accepted (x ω))
    (hr : ∀ ω, g ω → ∀ i, TurnRead.rank (x ω) i = (R ω).r i)


include hx hr in
theorem readable_neighbor (T : ℕ → ℝ) (r : Fin (n+1)) (h : ℕ) (right : Bool)
    (hk : m-j.val/2 ≤ k)
    (he : ∀ ω, g ω → ∃ i, i ∈ (R ω).occupied h ∧
      (if right then (R ω).index h r + 1 = i else i+1 = (R ω).index h r) ∧
      A₀.z ω = coords ((R ω).block h i) (m-j.val/2) T) :
    Readable x g A₀ := by
  intro B hb c
  cases c with
  | none => exact Under.zero
  | some a =>
    let w : Slice.Row (m-j.val/2) (D P j.val) A₀.H.d A₀.H.f A₀.H.c B.selected B.excess
        (U P j.val) := a
    refine Under.mk (sumOf fun v : w.Lists =>
      (nearBatch r h right (range (perfect (m-j.val/2)).size)
        (fun _ => m-j.val/2) (fun i => i+1)
        (fun i z => w.factor A₀.seed v i (T z))).scale (w.gate (2^A₀.H.f) v))
      (w.seek_states_le (perfect_scale B hb)) ?_ ?_
    · apply Flow.TreeGram.Bits.sumOf
      intro v
      apply Flow.TreeGram.Bits.scale
      · apply nearBatch_bits
        intro i hi t
        exact Flow.TreeGram.Bit.indicator _
      exact Flow.TreeGram.Bit.indicator _
    intro ω hω
    obtain ⟨i,hi,hu,hz⟩ := he ω hω
    refine Eq.trans ?_ (w.tensor A₀.seed (A₀.W ω) (A₀.hz ω))
    rw [sumOf_value,(A₀.W ω).scale]
    refine congrArg Rat.cast (sum_congr rfl fun v _ => ?_)
    rw [scale_value,nearBatch_value _ _ _ _ _ _ _ (hx ω hω) (hr ω hω) hi hu
      (fun _ _ => hk) (fun z hz => by rw [perfect_size] at hz; have := mem_range.mp hz; omega),hz]
    rfl

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
