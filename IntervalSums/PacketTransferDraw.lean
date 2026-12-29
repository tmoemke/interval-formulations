/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Support of a paired draw

A positive joint draw chooses each side in the support of the side
law. Every source address, copied or fresh, belongs to the support of
the corresponding mixture. These conclusions do not use exchangeability.
-/
namespace IntervalSums.Upper.NamedKey.Drawn
open Classical Flow GridFit Finset
noncomputable section

variable {X Y I J C : Type} {L R : Law X} {K : X → Law Y} {x : X} {y : Y}

theorem property (hx : Drawn L x) {P : X → Prop} (hp : L.Supports P) : P x := by
  obtain ⟨i,hi,rfl⟩ := hx
  exact hp i hi

theorem changeLaw (hx : Drawn L x) (h : ∀ f, L.avg f = R.avg f) : Drawn R x := by
  obtain ⟨i,hi,rfl⟩ := hx
  by_contra hn
  let f := fun y => if y = L.draw i then (1:ℝ) else 0
  have h₀ : R.avg f = 0 := by
    refine (R.avg_congr (g := fun _ => 0) fun j hj => if_neg fun e => hn ⟨j,hj,e⟩).trans ?_
    simp [Law.avg]
  have h₁ : 0 < L.avg f := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun j => L.weight j * f (L.draw j))
      (s := univ) (fun j _ => mul_nonneg (L.nonneg j) (by unfold f; split <;> norm_num))
      (mem_univ i))
    simpa [f] using hi
  exact h₁.ne (h₀.symm.trans (h f).symm)

theorem bind (hy : Drawn (L.bind K) y) : ∃ a, Drawn L a ∧ Drawn (K a) y := by
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := hy
  exact ⟨L.draw i,⟨i,pos_of_mul_pos_left hp ((K _).nonneg j),rfl⟩,
    j,pos_of_mul_pos_right hp (L.nonneg i),rfl⟩

theorem of_bind (hx : Drawn L x) (hy : Drawn (K x) y) : Drawn (L.bind K) y := by
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  exact ⟨⟨i,j⟩,mul_pos hi hj,rfl⟩

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

theorem coord {A : I → Type} {L : ∀ i, Law (A i)} {x : ∀ i, A i}
    (hx : Drawn (Law.together L) x) (i : I) : Drawn (L i) (x i) := by
  obtain ⟨j,hj,rfl⟩ := hx
  refine ⟨j i,lt_of_le_of_ne ((L i).nonneg _) (Ne.symm ?_),rfl⟩
  intro h
  change 0 < ∏ a, (L a).weight (j a) at hj
  exact hj.ne' (prod_eq_zero (mem_univ i) h)

theorem iid {v : I → X} (hv : Drawn (L.iid I) v) (i : I) : Drawn L (v i) :=
  coord (A := fun _ : I => X) (L := fun _ => L) hv i

variable {q t l : ℕ} {μ : Law Bool} {v : Bool → Law X}
    {d : Draw X I C q t l}

theorem experiment [∀ b, Nonempty (I ↪ Child q t l b)] (hd : Drawn (Draw.experiment μ v q t l) d) :
    (∀ i, Drawn μ (d.sel i).1) ∧ (∀ j, Drawn (v j.1) (d.kids j)) ∧
      ∀ a, Drawn (μ.bind v) (d.parent a) := by
  obtain ⟨sel,hs,h⟩ := hd.bind
  obtain ⟨kids,hk,h⟩ := h.bind
  obtain ⟨fresh,hf,_,_,he⟩ := h.bind
  change (⟨sel,kids,fresh⟩ : Draw X I C q t l) = d at he
  subst d
  have h₁ : ∀ i, Drawn μ (sel i).1 := by
    obtain ⟨⟨names,perms⟩,hp,rfl⟩ := hs
    have hh : Drawn (μ.iid I) ((μ.iid I).draw names) :=
      ⟨names,pos_of_mul_pos_left hp
        ((Law.uniform ((b : Bool) → (I ↪ Child q t l b))).nonneg perms),rfl⟩
    exact fun i => hh.iid i
  have h₂ : ∀ j : Place q t l, Drawn (v j.1) (kids j) :=
    coord (A := fun _ : Place q t l => X) (L := fun j => v j.1) hk
  refine ⟨h₁,h₂,?_⟩
  rintro (i|j)
  · exact of_bind (h₁ i) (h₂ (sel i))
  · exact hf.iid j

end
end IntervalSums.Upper.NamedKey.Drawn
