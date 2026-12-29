/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformFamilyCode
public import IntervalSums.UniformBinJoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering verifier tests from a compressed table

At fixed tuple and code a verification header may depend on estimated
endpoint replies. A separate transcript for each endpoint, with a
shared seed, suffices to impose all of its tests. The incidence family
and seed can vary with the objective.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Family
open Classical Finset Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V K C B J : Type}
    [Fintype Ω] [DecidableEq V] [Fintype K] [NeZero e]
    (F : Family m P e Ω V K) (x : Ω → Flow.Tree V) (d : CatalogueData n m P r e Ω V)

theorem observable (ha : F.Agrees x d) (hb : ∀ v w b, d.raw v w b = .blank)
    (N : Ω → C → ℝ)
    (hN : ∀ (c : F.Column) (f : Ω → ℝ), (∀ ω, 0 ≤ f ω) →
      (∀ ω ξ, F.On x c.1 c.2.1 ω → F.On x c.1 c.2.1 ξ →
        d.choose ω c.1 = d.choose ξ c.1 → f ω = f ξ) →
      Observable N (fun ω => f ω * F.records x ω c))
    (z : (d.layout x).Column) :
    Observable N (fun ω => (d.layout x).records ω z) := by
  obtain ⟨t,ht,he⟩ := d.omit_panel x hb z
  have he' : (fun ω => (d.layout x).records ω z) =
      fun ω => t * ∑ k, F.part x d z k ω := by
    funext ω
    rw [he]
    simp [part]
  rw [he']
  apply Observable.scale _ ht
  apply Observable.sum (F.part x d z)
  intro k
  rcases F.part_factor x d ha z k with h | ⟨q,h⟩
  · rw [show F.part x d z k = fun _ => 0 from funext h]
    exact Observable.zero _
  rw [funext h]
  apply hN ⟨z.1,k,q⟩ _ (fun _ => ite_nonneg zero_le_one le_rfl)
  intro ω ξ _ _ h
  change d.choose ω z.1 = d.choose ξ z.1 at h
  simp only [Matches,h]
  split_ifs <;> rfl

omit [Fintype Ω] [Fintype K] [NeZero e] in
theorem support_factor {Y : Type} (c : F.Column) (y : Ω → Y)
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (he : ∀ ω ξ, F.On x c.1 c.2.1 ω → F.On x c.1 c.2.1 ξ →
      y ω = y ξ → f ω = f ξ) :
    ∃ g : Y → ℝ, (∀ a, 0 ≤ g a) ∧
      (fun ω => f ω * F.records x ω c) = fun ω => g (y ω) * F.records x ω c := by
  let S := fun a ω => F.On x c.1 c.2.1 ω ∧ y ω = a
  let g := fun a => if h : ∃ ω, S a ω then f h.choose else 0
  refine ⟨g,fun a => ?_,funext fun ω => ?_⟩
  · unfold g
    split
    · exact hf _
    exact le_rfl
  by_cases h : F.On x c.1 c.2.1 ω
  · have H : ∃ ξ, S (y ω) ξ := ⟨ω,h,rfl⟩
    rw [show g (y ω) = f H.choose from dif_pos H,
      he ω H.choose h H.choose_spec.1 H.choose_spec.2.symm]
  simp [records,h]

theorem direct (ha : F.Agrees x d) (hb : ∀ v w b, d.raw v w b = .blank)
    (hh : ∀ v k ω ξ, F.On x v k ω → F.On x v k ξ → d.choose ω v = d.choose ξ v)
    (z : (d.layout x).Column) :
    Observable (F.records x) (fun ω => (d.layout x).records ω z) := by
  apply F.observable x d ha hb
  intro c f hf he
  obtain ⟨g,hg,h⟩ := F.support_factor x c (fun _ => ()) f hf
    (fun ω ξ hω hξ _ => he ω ξ hω hξ (hh _ _ _ _ hω hξ))
  rw [h]
  exact (Observable.entry _ _).scale (hg ())

variable {U R a : ℕ} {hU : 0 < U}

def table (hU : 0 < U) (R : ℕ) (y : V → K → Ω → B → Comparison.Number a)
    (ω : Ω) (c : Uniform.Column hU R B F.Column) :=
  Uniform.records hU R (y c.2.2.1 c.2.2.2.1) (F.records x) ω c

omit [Fintype Ω] [Fintype K] [NeZero e] in
theorem table_nonneg (hU : 0 < U) (R : ℕ)
    (y : V → K → Ω → B → Comparison.Number a) (ω : Ω) (c : Uniform.Column hU R B F.Column) :
    0 ≤ F.table x hU R y ω c :=
  Uniform.records_nonneg _ _ _ _ (F.nonneg x) _ _

theorem joint [Fintype J] (ha : F.Agrees x d) (hb : ∀ v w b, d.raw v w b = .blank)
    (y : V → K → Ω → B → Comparison.Number a)
    (s : V → K → Comparison.Seed U hU) (g : V → K → B → Uniform.Incidences J)
    (hg : ∀ v k b, (g v k b).count ≤ R)
    (hh : ∀ v k ω ξ, F.On x v k ω → F.On x v k ξ →
      Uniform.replies (s v k) (g v k) (y v k ω) =
      Uniform.replies (s v k) (g v k) (y v k ξ) → d.choose ω v = d.choose ξ v)
    (z : (d.layout x).Column) :
    Observable (F.table x hU R y) (fun ω => (d.layout x).records ω z) := by
  apply F.observable x d ha hb
  intro c f hf he
  let v := c.1
  let k := c.2.1
  obtain ⟨l,hl,h⟩ := F.support_factor x c
    (fun ω => Uniform.replies (s v k) (g v k) (y v k ω)) f hf
    (fun ω ξ hω hξ e => he ω ξ hω hξ (hh _ _ _ _ hω hξ e))
  rw [h]
  let M := fun (ω : Ω) (_ : Unit) => F.records x ω c
  have H := Uniform.joint_test (y v k) M (s v k) (g v k) (hg v k) ()
    (fun ω => l (Uniform.replies (s v k) (g v k) (y v k ω))) (fun _ => hl _)
    (fun _ _ e => congrArg l e)
  intro p hp
  exact H p (fun u => hp (u.1,u.2.1,c))

end
end IntervalSums.Upper.NamedKey.GridFit.Family
