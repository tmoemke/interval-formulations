/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPriceSize
public import IntervalSums.GramTimeBudget
public import IntervalSums.GramProgramTime
public import IntervalSums.GramPrecision
public import IntervalSums.EnumerateProducts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit cost of assembling the rational coefficient table

The cost model charges a fixed polynomial in the input length and the
arithmetic bit width per counted step. The width includes room for a
sign and for both cross products before reduction of a rational sum.
-/

namespace IntervalSums.Signed.Gram.Grammar

open Enumerate Upper Upper.NamedKey.GridFit Mixed

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def stepBits (w : ℕ) := 2 * (w+1) + 1

theorem step_products {w : ℕ} {x y : ℚ}
    (hx : Flow.TreeGram.Fits w x) (hy : Flow.TreeGram.Fits w y) :
    Products (stepBits w - 1) x y := by
  have fit {z : ℚ} (h : Flow.TreeGram.Fits w z) : Bits (w+1) z := by
    constructor
    · rw [pow_succ']
      exact Nat.mul_le_mul_left _ h.1
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ h.2
  rw [stepBits,Nat.add_sub_cancel,two_mul]
  exact (fit hx).products (fit hy)

def workPower (u v r : ℕ) := (1000+16*u) + (u+2*v+155)*r

def workDegree (C₀ u v r : ℕ) := Time.D' C₀ (workPower u v r)

private theorem charge {B L u v r a : ℕ} (hB : 2 ≤ B) (hL : L ≤ B)
    (ha : Within B a (1000+16*u)) :
    Within B (a * (L + stepBits (B^(u+2*v+148)))^r) (workPower u v r) := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have hw : Within B (B^(u+2*v+148)) (u+2*v+148) := le_rfl
  have hp := Within.add hB ((Within.one hB).mul (hw.add hB h₁)) h₁
  have hs : Within B (L + stepBits (B^(u+2*v+148))) (u+2*v+155) :=
    Within.raise hB ((Within.one hL).add hB hp) (by omega)
  exact ha.mul (hs.pow r)

private theorem same_card {T : Type} {a b : Fintype T} {B k : ℕ}
    (ha : Within B (@Fintype.card T a) k) : Within B (@Fintype.card T b) k := by
  rw [Subsingleton.elim b a]
  exact ha

section

variable {n k : ℕ} {S A I Z C : Type} [Fintype I] [DecidableEq A]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    (X : C → Test (TurnRead.Choice P V k)) (Y : Z → Test (TurnRead.Choice P V k))
    [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (TurnRead.Choice P V k)]
    [Fintype (Nodes n V.H (Scale.digits ε) k S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) k S)]
    [DecidablePred (TurnRead.base P V k).root]

def Work (m : ℕ) (R : ℝ) (r L : ℕ) : Prop :=
  ∃ w : ℕ, Precision X Y (m := m) w ∧
    (((program X Y (Full.cap m)).ops * (L + stepBits w)^r : ℕ) : ℝ) ≤ R

end

section

variable {n m B L c u v : ℕ} {S A I Z C : Type} [Fintype I] [Fintype S]
    [Fintype A] [Fintype Z] [Fintype C] [DecidableEq A] [DecidableEq C] [DecidableEq Z]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}

local notation "k₀" => Size.memory m
local notation "T₀" => TurnRead.Choice P V k₀
local notation "N₀" => Nodes n V.H (Scale.digits ε) k₀ S
local notation "b₀" => 2^exponent B n (Fintype.card Z) m u c

variable [Fintype (TurnRead.Choice P V (Size.memory m))]
    [Fintype (Nodes n V.H (Scale.digits ε) (Size.memory m) S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) (Size.memory m) S)]
    [DecidablePred (TurnRead.base P V (Size.memory m)).root]

theorem work_within (X : C → Test T₀) (Y : Z → Test T₀) (r : ℕ)
    (a : Resources B P V m) (hL : L ≤ B) (hC : Fintype.card C ≤ B)
    (hc : Within B c v)
    (hd : ∃ d, Limits m c d b₀ ∧ (∀ i, Ready B u d b₀ (X i)) ∧ ∀ z, Ready B u d b₀ (Y z)) :
    ∃ w : ℕ, Precision X Y (m := m) w ∧
      Within B ((program X Y (Full.cap m)).ops * (L + stepBits w)^r) (workPower u v r) := by
  have hN : Within B (Fintype.card N₀) 104 := same_card a.nodes
  have hT : Within B (Fintype.card T₀) 104 := same_card a.choice
  obtain ⟨d,h,hm,hy⟩ := hd
  refine ⟨_,precision X Y a.toAllowance a.addresses hc hN hT h hm hy,?_⟩
  apply charge a.toAllowance.two hL
  exact program_within X Y a.toAllowance.enough a.length a.height a.alphabet a.addresses
    hC a.toAllowance.cap hN hT (fun i => (hm i).states) (fun z => (hy z).states)

end

noncomputable section

abbrev memoryAt (ε : ℝ) := Size.memory (height 17 (1/ε))

section

variable {n N L c : ℕ} {S A I Z C : Type} [Fintype I] [Fintype S]
    [Fintype A] [Fintype Z] [Fintype C] [DecidableEq A] [DecidableEq C] [DecidableEq Z]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (TurnRead.Choice P V (memoryAt ε))]
    [Fintype (Nodes n V.H (Scale.digits ε) (memoryAt ε) S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) (memoryAt ε) S)]
    [DecidablePred (TurnRead.base P V (memoryAt ε)).root]

theorem work_bound (C₀ u v r : ℕ) (p : Exponent)
    (X : C → Test (TurnRead.Choice P V (memoryAt ε)))
    (Y : Z → Test (TurnRead.Choice P V (memoryAt ε)))
    (hn : 2 ≤ n) (hN : n ≤ N) (he : 0 < ε) (he' : ε ≤ 1)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hC : (Fintype.card C:ℝ) ≤ (2:ℝ)^((C₀:ℝ) * (1/ε * rate p n (1/ε))) * (N:ℝ)^C₀)
    (hc : c ≤ L^v)
    (hd : let B := Time.B n N ε p C₀ + L
          let m := height 17 (1/ε)
          let b := 2^exponent B n (Fintype.card Z) m u c
          ∃ d, Limits m c d b ∧ (∀ i, Ready B u d b (X i)) ∧ ∀ z, Ready B u d b (Y z)) :
    Work X Y (height 17 (1/ε))
      ((2:ℝ)^((workDegree C₀ u v r:ℝ) * (1/ε * rate p n (1/ε))) *
        (L:ℝ)^(workDegree C₀ u v r)) r L := by
  let B := Time.B n N ε p C₀ + L
  have hb : (Enumerate.budget (4*N) ε)^2 ≤ B :=
    (Time.enumeration n N ε p C₀).trans (Nat.le_add_right _ _)
  have a := resources_sq V he he' (by omega) (by omega) (by omega) (by omega) hb
  have hL' : L ≤ B := Nat.le_add_left _ _
  have hC' : Fintype.card C ≤ B :=
    (Nat.cast_le.mp (hC.trans (Time.columns n N ε p C₀))).trans (Nat.le_add_right _ _)
  have hc' : Within B c v := hc.trans (Nat.pow_le_pow_left hL' v)
  obtain ⟨w,hw,hops⟩ := work_within X Y r a hL' hC' hc' hd
  exact ⟨w,hw,Time.cost_le p C₀ _ hn hN he he' hL hops⟩

end

theorem work (C₀ u v r : ℕ) :
    ∃ D : ℕ, ∀ {n N L c : ℕ} {S A I Z C : Type} [Fintype I] [Fintype S]
      [Fintype A] [Fintype Z] [Fintype C] [DecidableEq A] [DecidableEq C] [DecidableEq Z]
      {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
      [Fintype (TurnRead.Choice P V (memoryAt ε))]
      [Fintype (Nodes n V.H (Scale.digits ε) (memoryAt ε) S)]
      [DecidableEq (Nodes n V.H (Scale.digits ε) (memoryAt ε) S)]
      [DecidablePred (TurnRead.base P V (memoryAt ε)).root]
      (p : Exponent) (X : C → Test (TurnRead.Choice P V (memoryAt ε)))
      (Y : Z → Test (TurnRead.Choice P V (memoryAt ε))),
      2 ≤ n → n ≤ N → 0 < ε → ε ≤ 1 →
      Fintype.card I ≤ N → Fintype.card S ≤ N → Fintype.card A ≤ N → Fintype.card Z ≤ N →
      N ≤ L → (Fintype.card C:ℝ) ≤ (2:ℝ)^((C₀:ℝ) * (1/ε * rate p n (1/ε))) * (N:ℝ)^C₀ →
      c ≤ L^v →
      (let B := Time.B n N ε p C₀ + L
       let m := height 17 (1/ε)
       let b := 2^exponent B n (Fintype.card Z) m u c
       ∃ d, Limits m c d b ∧ (∀ i, Ready B u d b (X i)) ∧ ∀ z, Ready B u d b (Y z)) →
      Work X Y (height 17 (1/ε)) ((2:ℝ)^((D:ℝ) * (1/ε * rate p n (1/ε))) * (L:ℝ)^D) r L := by
  refine ⟨workDegree C₀ u v r,?_⟩
  intro n N L c S A I Z C _ _ _ _ _ _ _ _ P ε V _ _ _ _ p X Y
  exact work_bound C₀ u v r p X Y

end
end IntervalSums.Signed.Gram.Grammar
