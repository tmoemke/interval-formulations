/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Experiment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading raw marks from finite tables

The alphabet may record the visible descriptor together with the raw
position. Only pair entries are tested for order. Positivity passes
to every projection by the marginal equations, so these pair tests
control the support of every allowed tuple.
-/
namespace IntervalSums.Labels.Multi.Experiment
open Finset Classical
noncomputable section

variable {P A C : Type} [Fintype A] (ord : P → P → Prop)
    (allows : Finset P → Prop) (read : P → A → ℝ)
    (code : ∀ K : Finset P, (K → A) → C) (w : C → ℝ)

def rawRestrict {K J : Finset P} (sub : K ⊆ J) (z : J → A) (p : K) :=
  z ⟨p.val, sub p.property⟩

def rawValue (K : Finset P) (z : K → A) (p : P) :=
  if h : p ∈ K then read p (z ⟨p,h⟩) else 0

def raw : Experiment P C where
  ord := ord
  allows := allows
  Ω K := K → A
  finite _ := inferInstance
  code := code
  factor _ _ := 1
  pos _ _ := zero_le_one
  value := rawValue read

def RawMarginals : Prop :=
  ∀ {K J : Finset P} (sub : K ⊆ J), allows K → allows J → ∀ y : K → A,
    (∑ z with rawRestrict sub z = y, w (code J z)) = w (code K y)

def RawPairs : Prop :=
  ∀ p r, ord p r → allows {p,r} → ∀ z : ({p,r} : Finset P) → A,
    0 < w (code {p,r} z) →
      read p (z ⟨p,by simp⟩) ≤ read r (z ⟨r,by simp⟩)

theorem raw_positive (hn : ∀ c, 0 ≤ w c) (hm : RawMarginals allows code w)
    {K J : Finset P} (sub : K ⊆ J) (hk : allows K) (hj : allows J)
    {z : J → A} (hz : 0 < w (code J z)) :
    0 < w (code K (rawRestrict sub z)) := by
  rw [← hm sub hk hj]
  exact hz.trans_le (single_le_sum (f := fun y => w (code J y)) (fun _ _ => hn _)
    (mem_filter.mpr ⟨mem_univ _,rfl⟩))

theorem raw_good (down : ∀ {K J : Finset P}, K ⊆ J → allows J → allows K)
    (hn : ∀ c, 0 ≤ w c) (hm : RawMarginals allows code w)
    (ho : RawPairs ord allows read code w) : (raw ord allows read code).Good w where
  nonneg := hn
  consistent := by
    intro K J sub hk hj f hf
    simp only [mean,raw,mul_one]
    rw [← sum_fiberwise univ (rawRestrict (A := A) sub)]
    refine sum_congr rfl fun y _ => ?_
    rw [← hm sub hk hj y, sum_mul]
    refine sum_congr rfl fun z hz => congrArg (w (code J z) * ·) (hf _ _ ?_)
    intro p hp
    rw [← (mem_filter.mp hz).2]
    simp only [rawValue,dif_pos hp,dif_pos (sub hp),rawRestrict]
  ordered := by
    intro K hk z hz p hp r hr hpr
    have sub : ({p,r} : Finset P) ⊆ K := insert_subset hp (singleton_subset_iff.mpr hr)
    have ha := down sub hk
    change 0 < w (code K z) * 1 at hz
    rw [mul_one] at hz
    have h := ho p r hpr ha _ (raw_positive allows code w hn hm sub ha hk hz)
    simp only [raw,rawValue,dif_pos hp,dif_pos hr]
    exact h

end
end IntervalSums.Labels.Multi.Experiment
