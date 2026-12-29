/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformFamilyProgram
public import IntervalSums.UniformKeySize
public import IntervalSums.UniformBinSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cardinality of a physical table indexed by a short code

The code is stored once per tuple. Each layer stores one seed and a
vector of physical rows. The comparison transcripts are shared by all
layers. This bound holds without a restriction on the moment.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Family
open Classical Finset Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n N u e r : ℕ} {Ω V K : Type} {Q : ℝ} (F : Family m P e Ω V K)

private theorem sum_bound {J : Type} [Fintype J] {B : J → Type} [∀ j, Finite (B j)]
    {W : ℕ} (h : ∀ j, Nat.card (B j) ≤ W) :
    Nat.card (Σ j, B j) ≤ Nat.card J * W := by
  rw [Nat.card_sigma]
  simpa only [smul_eq_mul,card_univ,Nat.card_eq_fintype_card] using
    sum_le_card_nsmul univ (fun j => Nat.card (B j)) W (fun j _ => h j)

theorem rows_bound (R : Resources n m P N Q u) (v : V) (k : K) (b : Fin e) :
    Nat.card (F.Rows v k b) ≤ 2^(2*u) := by
  letI : ∀ s, Finite (F.layer v k s b).Rows := fun s => (family m).physical_finite _ _
  letI := Fintype.ofFinite (PhysicalSeeds m P)
  rw [two_mul,pow_add]
  exact (sum_bound (fun s => R.rows (family m) (F.layer v k s b).1)).trans
    (Nat.mul_le_mul_right _ R.seed)

theorem count [Finite V] [Finite K] (R : Resources n m P N Q u) :
    Nat.card F.Column ≤ Nat.card V * Nat.card K * 2^(2*e*u) := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite K
  rw [Nat.mul_assoc]
  apply sum_bound
  intro v
  apply sum_bound
  intro k
  rw [Nat.card_pi]
  apply (prod_le_prod' (fun b _ => F.rows_bound R v k b)).trans
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,show 2*u*e = 2*e*u by ring]

theorem count_bits [Finite V] [Finite K] (R : Resources n m P N Q u)
    {i j : ℕ} (hv : Nat.card V ≤ 2^(i*u)) (hk : Nat.card K ≤ 2^(j*u)) :
    Nat.card F.Column ≤ 2^((i+j+2*e)*u) := by
  rw [add_mul,add_mul,pow_add,pow_add]
  exact (F.count R).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hv hk))

def fromCodes (d : CatalogueData n m P r e Ω V) (g : V → K → Headers n m P r)
    (k : V → Ω → K) : Family m P e Ω V K where
  code := k
  layer v i s b := d.bundle v (g v i,s) b

theorem fromCodes_observable [Fintype Ω] [DecidableEq V] [Fintype K] [NeZero e]
    (x : Ω → Flow.Tree V) (d : CatalogueData n m P r e Ω V)
    (g : V → K → Headers n m P r) (k : V → Ω → K)
    (hb : ∀ v w b, d.raw v w b = .blank)
    (hk : ∀ v ω, 0 < (x ω).count v → g v (k v ω) = d.choose ω v)
    (z : (d.layout x).Column) :
    Observable ((fromCodes d g k).records x) (fun ω => (d.layout x).records ω z) := by
  apply direct _ x d _ hb _ z
  · intro v ω h s b
    simp only [fromCodes,hk v ω h]
  intro v i ω ξ hω hξ
  rw [← hk v ω hω.1,← hk v ξ hξ.1]
  exact congrArg (g v) (hω.2.trans hξ.2.symm)

end
end IntervalSums.Upper.NamedKey.GridFit.Family
