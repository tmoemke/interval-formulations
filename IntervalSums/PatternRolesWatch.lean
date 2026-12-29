/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesOrigins
public import IntervalSums.SourceScope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous verification contexts

Each occupied verification coordinate tests one part of a candidate
context. A mismatch annihilates the product, while all other entries
have weight one. Adding a disjoint family of paired grids preserves
the test, including when several coordinates inspect one origin.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e P h n r : ℕ} {R V Ω Z : Type}

structure Checks (m e P : ℕ) (Ω V Z : Type) where
  ix : V ↪ Fin e × Source m
  test : V → Layer m P Ω Z
  ok : V → Ω → Z → Prop
  weight : ∀ j z ω, (((test j).atCell (ix j).2).read z).weight ω =
    if ok j ω z then 1 else 0

namespace Checks

variable (d : Checks m e P Ω V Z) (H : PhysicalHeaders m)

def background : Fin e → Layer m P Ω Z := fill d.ix d.test (Origins.blank H)

theorem at_test (j : V) (z : Z) (ω : Ω) :
    (((d.background H (d.ix j).1).atCell (d.ix j).2).read z).weight ω =
      if d.ok j ω z then 1 else 0 := by
  rw [background,fill,merge_weight,pick_at,d.weight]

theorem unused (b : Fin e) (i : Source m) (h : ∀ j, d.ix j ≠ (b,i)) (z : Z) (ω : Ω) :
    (((d.background H b).atCell i).read z).weight ω = 1 :=
  congrFun (fill_other d.ix d.test (Origins.blank H) b i h z).1 ω

theorem product (z : Z) (ω : Ω) :
    ∏ b, (d.background H b).weight z ω = if ∀ j, d.ok j ω z then 1 else 0 := by
  split
  · rename_i h
    apply prod_eq_one
    intro b _
    apply prod_eq_one
    intro i _
    by_cases hj : ∃ j, d.ix j = (b,i)
    · obtain ⟨j,hj⟩ := hj
      have ha := d.at_test H j z ω
      rw [hj,if_pos (h j)] at ha
      exact ha
    · exact d.unused H b i (fun j he => hj ⟨j,he⟩) z ω
  · rename_i h
    obtain ⟨j,hj⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ (d.ix j).1)
    apply prod_eq_zero (mem_univ (d.ix j).2)
    rw [at_test,if_neg hj]

variable {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)
    (c : Fin 16 ↪ Fin e) (gate : Ω → Prop) (header : Fin e → Context n m P r)

theorem mass [NeZero e] (sep : ∀ j u, d.ix j ≠ paired roles c k h u)
    (z : Z) (ω : Ω) :
    (Layer.view gate (a.packed c (d.background H)) header z).mass ω =
      if gate ω ∧ ∀ j, d.ok j ω z then 1 else 0 := by
  rw [a.mass c (d.background H) gate header
    (fun u z ω => d.unused H _ _ (fun j => sep j u) z ω),d.product]
  by_cases hg : gate ω <;> simp [hg]

end Checks
end
end IntervalSums.Upper.NamedKey.PatternRoles
