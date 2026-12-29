/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The tables printed on the finite and uniform branches have the required lifts. -/
namespace IntervalSums.ReportRaw.Raw
open MixedService Machine Machine.Words CutGraph CutPaths CutLocal VectorLP
noncomputable section
set_option maxHeartbeats 650000

variable {V G I : Type} {n : ℕ} [Fintype I] (p : Raw V G I n)
def bits (q : ℕ) := if q = 0 then U p.source else F p.source q
def tables (q : ℕ) := if q = 0 then uniformTable p.source else finiteTable p.source p.μ q

theorem lengths (q : ℕ) (c : Unit) (j : ℕ) : (p.tables q c j).length = 2^p.bits q := by
  unfold bits tables; split
  · exact uniform_length ..
  · exact finite_length ..

theorem bits_eq (q : ℕ) : p.bits q = MixedService.width (Fintype.card I) n q p.ε := by
  unfold bits MixedService.width U F VectorBudget.uniformWidth VectorBudget.finiteWidth
  rw [CutDyadic.height_eq,CutDyadic.resolution_eq,p.accuracy,Fintype.card_unit]
  split
  · rfl
  · rw [CutConstruct.width_eq,Rat.cast_pow,Rat.cast_div,p.accuracy,Rat.cast_ofNat]; rfl

theorem uniform_lift (y : p.X.Path) :
    ∃ x : p.X.Expanded (U p.source), x.1 = y ∧
      ∀ i, (p.X.machine p.ε).bad (uniformTable p.source) x i = 0 := by
  obtain ⟨x,hx⟩ := exact_spec p.source (exactRows p.source)
    Records.complete (Records.length ..) y
  refine ⟨x.val,hx,?_⟩
  have h := x.property
  change ∀ i, (p.source.X.build p.source.ε).bad (uniformTable p.source) x.val i = 0 at h
  unfold MixedService.Input.machine
  rw [← p.accuracy]
  exact h

theorem finite_lift [Nonempty I] (q : ℕ) (y : p.X.Path) :
    ∃ x : p.X.Expanded (F p.source q), x.1 = y ∧
      (∑ i, p.μR i * (p.X.machine p.ε).bad (finiteTable p.source p.μ q) x i) ≤
        ((p.ε:ℝ)/4)^q := by
  have e := p.source.positive
  have h := (CutConstruct.witnesses (p.source.X.build p.source.ε) p.μ
    (fun i => (p.positive i).le) (δ := (p.source.ε/4)^q) (by positivity)).2 y
  have hr := p.source.Z.represents p.source.X p.source.label p.source.models p.source.ε
  unfold F VectorBudget.finiteWidth
  rw [CutDyadic.height_eq,CutDyadic.resolution_eq]
  obtain ⟨x,hx,hb⟩ := h
  refine ⟨x,hx,?_⟩
  unfold finiteTable
  rw [CutDyadic.resolution_eq]
  unfold Signed.prepared Signed.u
  rw [hr.levels,p.source.models.left,p.source.models.right]
  have hw : (∑ i, (p.μ i : ℝ)) = 1 := p.normalized
  rw [hw,mul_one,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at hb
  apply le_trans _ (pow_le_pow_left₀ (a := (p.source.ε:ℝ)/4) (by positivity) (n := q)
    (by rw [p.accuracy]; have : (0:ℝ) < p.ε := by exact_mod_cast p.pos
        linarith))
  unfold CutVector.charge at hb
  unfold MixedService.Input.machine
  rw [← p.accuracy]
  exact hb

theorem good [Nonempty I] (q : ℕ) :
    p.X.Good (p.bits q) q p.ε p.μR (p.tables q) := by
  refine ⟨p.lengths q,fun y => ?_⟩
  unfold tables bits
  by_cases h : q = 0
  · rw [if_pos h,if_pos h]
    obtain ⟨x,e,t⟩ := p.uniform_lift y
    refine ⟨x,e,fun _ => t,?_⟩
    simp [t,MixedTransfer.budget,h]
  · rw [if_neg h,if_neg h]
    obtain ⟨x,e,t⟩ := p.finite_lift q y
    exact ⟨x,e,fun a => (h a).elim,by simpa only [MixedTransfer.budget, if_neg h] using t⟩

end
end IntervalSums.ReportRaw.Raw
