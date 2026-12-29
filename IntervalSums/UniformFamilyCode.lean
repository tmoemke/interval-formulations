/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A compressed catalogue with one code per occupied tuple

The code controls all physical rows, but it need not control the
additional header tests used by the verifier. These will be imposed
separately. Agreement of physical rows is only required on the support
of the tuple. The seed can be chosen independently in every layer.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V K : Type}

def Bundle.point (a : Bundle m P Ω) (ω : Ω) :
    Σ H, ∀ i, Option (Row (family m) H P i) → ℝ :=
  ⟨a.1,fun i => (a.2 i).row ω⟩

theorem Bundle.move_on {a b : Bundle m P Ω} (p : a.Rows) {S : Ω → Prop}
    (hs : ∃ ω, S ω) (h : ∀ ω, S ω → a.point ω = b.point ω) :
    ∃ q : b.Rows, ∀ ω, S ω → a.value p ω = b.value q ω := by
  obtain ⟨ω,hω⟩ := hs
  rcases a with ⟨H,A⟩
  rcases b with ⟨H',B⟩
  have he : H = H' := congrArg Sigma.fst (h ω hω)
  subst H'
  refine ⟨p,fun ξ hξ => ?_⟩
  have he' : (fun i => (A i).row ξ) = (fun i => (B i).row ξ) :=
    eq_of_heq (Sigma.mk.inj (h ξ hξ)).2
  exact prod_congr rfl fun i _ => congrFun (congrFun he' i) _

structure Family (m P e : ℕ) (Ω V K : Type) where
  code : V → Ω → K
  layer : V → K → PhysicalSeeds m P → Fin e → Bundle m P Ω

namespace Family
variable (F : Family m P e Ω V K)

abbrev Rows (v : V) (k : K) (b : Fin e) :=
  Σ s : PhysicalSeeds m P, (F.layer v k s b).Rows

abbrev Column := Σ v, Σ k, ∀ b, F.Rows v k b

instance finiteRows (v : V) (k : K) (b : Fin e) : Finite (F.Rows v k b) := by
  letI : ∀ s, Finite (F.layer v k s b).Rows := fun s => (family m).physical_finite _ _
  unfold Rows
  infer_instance

instance [Finite V] [Finite K] : Finite F.Column := by
  unfold Column
  infer_instance

variable [DecidableEq V] (x : Ω → Flow.Tree V) (d : CatalogueData n m P r e Ω V)

def On (v : V) (k : K) (ω : Ω) := 0 < (x ω).count v ∧ F.code v ω = k

def records (ω : Ω) (c : F.Column) :=
  if F.On x c.1 c.2.1 ω then
    ∏ b, (F.layer c.1 c.2.1 (c.2.2 b).1 b).value (c.2.2 b).2 ω else 0

theorem nonneg (ω : Ω) (c : F.Column) : 0 ≤ F.records x ω c :=
  ite_nonneg (prod_nonneg fun _ _ => Bundle.nonneg _ _ _) le_rfl

def Agrees : Prop :=
  ∀ v ω, 0 < (x ω).count v → ∀ s b,
    (d.bundle v (d.choose ω v,s) b).point ω =
    (F.layer v (F.code v ω) s b).point ω

def Matches (z : (d.layout x).Column) (ω : Ω) : Prop :=
  ∀ b, (z.2 b).1.1 = d.choose ω z.1

def part (z : (d.layout x).Column) (k : K) (ω : Ω) : ℝ :=
  if F.code z.1 ω = k then d.physical x z ω else 0

theorem part_eq [NeZero e] (z : (d.layout x).Column) (k : K) (ω : Ω) :
    F.part x d z k ω =
    if F.On x z.1 k ω ∧ Matches x d z ω then
      ∏ b, (d.bundle z.1 (z.2 b).1 b).value (z.2 b).2.2 ω else 0 := by
  by_cases hc : F.code z.1 ω = k
  · rw [part,if_pos hc,CatalogueData.physical]
    split_ifs with h
    · exact prod_congr rfl fun b _ => if_pos ⟨h.1.1,h.2 b⟩
    have hg : ¬∀ b, d.gate x z.1 (z.2 b).1 ω :=
      fun g => h ⟨⟨(g 0).1,hc⟩,fun b => (g b).2⟩
    obtain ⟨b,hb⟩ := not_forall.mp hg
    exact prod_eq_zero (mem_univ b) (if_neg hb)
  rw [part,if_neg hc,if_neg (fun h => hc h.1.2)]

theorem part_factor [NeZero e] (ha : F.Agrees x d)
    (z : (d.layout x).Column) (k : K) :
    (∀ ω, F.part x d z k ω = 0) ∨ ∃ q : ∀ b, F.Rows z.1 k b, ∀ ω,
      F.part x d z k ω =
        (if Matches x d z ω then 1 else 0) * F.records x ω ⟨z.1,k,q⟩ := by
  let S := fun ω => F.On x z.1 k ω ∧ Matches x d z ω
  by_cases hs : ∃ ω, S ω
  · right
    have H (b : Fin e) := Bundle.move_on (a := d.bundle z.1 (z.2 b).1 b)
        (b := F.layer z.1 k (z.2 b).1.2 b) (z.2 b).2.2 hs (by
      intro ω h
      rw [← h.1.2,← ha z.1 ω h.1.1,← h.2 b])
    choose q hq using H
    refine ⟨fun b => ⟨(z.2 b).1.2,q b⟩,fun ω => ?_⟩
    rw [part_eq,records]
    by_cases h : F.On x z.1 k ω
    · by_cases hm : Matches x d z ω
      · rw [if_pos ⟨h,hm⟩,if_pos hm,one_mul,if_pos h]
        exact prod_congr rfl fun b _ => hq b ω ⟨h,hm⟩
      rw [if_neg (fun h => hm h.2),if_neg hm,zero_mul]
    rw [if_neg (fun g => h g.1),if_neg h,mul_zero]
  exact Or.inl fun ω => (F.part_eq x d z k ω).trans (if_neg (fun h => hs ⟨ω,h⟩))

end Family
end
end IntervalSums.Upper.NamedKey.GridFit
