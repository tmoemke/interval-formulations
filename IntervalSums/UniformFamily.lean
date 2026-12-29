/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Removing the constant raw panel

In a physical catalogue with constant raw answers a stored column is a
nonnegative scalar multiple of the product of its physical rows. The
scalar is independent of the word and shift, including when a stored
column is invalid.
-/
namespace IntervalSums.Upper.NamedKey
open Classical Finset Labels.Multi Labels.Multi.Joint GridFit
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V K : Type} {F : AllocationFamily m} {H : PhysicalHeaders m}

def readRow (F : AllocationFamily m) (H : PhysicalHeaders m) (p : F.PhysicalRows P H) :
    ∀ i, Row F H P i
  | ⟨k,.inl i⟩ => (p k).1 i
  | ⟨k,.inr (.inl i)⟩ => (p k).2.1 i
  | ⟨k,.inr (.inr (t,l))⟩ => (p k).2.2 t l

theorem readRow_rowsOf (y : ∀ i, Row F H P i) (i : Source m) :
    readRow F H (rowsOf F H y) i = y i := by
  rcases i with ⟨k,i|i|⟨t,l⟩⟩ <;> rfl

theorem LocalData.omit_panel (A : LocalData n P r Ω F H)
    (ha : ∃ a : A.Q → Answer n m P r, ∀ ω, A.raw ω = a) (c : Compact F H n P r) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ ω, A.records ω c =
      t * (A.mass ω * ∏ i, A.source ω i (some (readRow F H c.2 i))) := by
  obtain ⟨a,ha⟩ := ha
  by_cases h : ∃ p, write A.key F H p = c
  · obtain ⟨p,rfl⟩ := h
    refine ⟨Panel.truth 8 a p.val.1,?_,fun ω => ?_⟩
    · generalize p.val.1 = q
      unfold Panel at q
      cases q with
      | none => exact le_rfl
      | some q => simp only [Panel.truth]; split <;> norm_num
    unfold records
    rw [store_at _ _ _ _ _ _ p.property,entries,ha,mul_left_comm]
    congr 2
    exact prod_congr rfl fun i _ => by rw [(p.property.2 i).choose_spec,write,readRow_rowsOf]
  exact ⟨0,le_rfl,fun _ => by rw [records,store,dif_neg h,zero_mul]⟩

namespace GridFit

theorem Raw.constant (a : Raw n m P r Ω) (h : a = .blank) :
    ∃ u : a.Q → Answer n m P r, ∀ ω, a.raw ω = u := by
  subst a
  exact ⟨id,fun _ => rfl⟩

abbrev Bundle (m P : ℕ) (Ω : Type) := Σ H, ∀ i, Holder m P Ω H i

abbrev Bundle.Rows (a : Bundle m P Ω) := (family m).PhysicalRows P a.1

def Bundle.value (a : Bundle m P Ω) (p : a.Rows) (ω : Ω) : ℝ :=
  ∏ i, (a.2 i).row ω (some (readRow _ _ p i))

theorem Bundle.nonneg (a : Bundle m P Ω) (p : a.Rows) (ω : Ω) : 0 ≤ a.value p ω :=
  prod_nonneg fun _ _ => Holder.nonneg _ _ _

theorem Bundle.move {a b : Bundle m P Ω} (h : a = b) (p : a.Rows) :
    ∃ q : b.Rows, ∀ ω, a.value p ω = b.value q ω := by
  subst b
  exact ⟨p,fun _ => rfl⟩

namespace CatalogueData

variable (d : CatalogueData n m P r e Ω V) [DecidableEq V] (x : Ω → Flow.Tree V)

def bundle (v : V) (w : Context n m P r) (b : Fin e) : Bundle m P Ω :=
  ⟨((d.frame v w).atLayer b).H,fun i => (((d.frame v w).atLayer b).atCell i).data⟩

def physical (z : (d.layout x).Column) (ω : Ω) :=
  ∏ b, if d.gate x z.1 (z.2 b).1 ω then
    (d.bundle z.1 (z.2 b).1 b).value (z.2 b).2.2 ω else 0

theorem omit_panel (ha : ∀ v w b, d.raw v w b = .blank) (z : (d.layout x).Column) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ ω, (d.layout x).records ω z = t * d.physical x z ω := by
  choose t ht he using fun b => (d.data x z.1 b (z.2 b).1).omit_panel
    (Raw.constant _ (ha _ _ _)) (z.2 b).2
  refine ⟨∏ b, t b,prod_nonneg fun b _ => ht b,fun ω => ?_⟩
  rw [physical,← prod_mul_distrib]
  exact prod_congr rfl fun b _ => (he b ω).trans (by
    simp only [data,bundle,Bundle.value,ite_mul,one_mul,zero_mul])

end CatalogueData
end GridFit
end
end IntervalSums.Upper.NamedKey
