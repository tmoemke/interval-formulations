/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotDeletion
public import IntervalSums.PivotOrder
public import IntervalSums.TestLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Label laws obtained from a sparse family of pivot searches

A slot specifies a subsequence of the original marks and a threshold.
A mark passes the test when its proxy bin lies at or below the threshold.
The tests may also use any other antitone function into {0,1}.
All slots together have a label law of the original total mass, even
when their complete sequences of marks exceed the capacity.
-/
namespace IntervalSums.Comparison.Pivot
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C I : Type} {q : I → ℕ}
    {W : Table C} {zero : C}
    {entry : Budget.Entry x.size (walks s b) (steps U) → C}
    (B : Bins d m) (t : Seed U hU) (F : Scale x m a b s)
    (hz : W.mass zero = 0) (hw : Allows W entry (available x s b U))

def sparseLaw (hz : W.mass zero = 0) (hw : Allows W entry (available x s b U)) :
    SparseLaw (Fin x.size) ℕ s where
  μ K := if hK : K.card ≤ s then distribution B t F W zero entry K hK
    else distribution B t F W zero entry ∅ (by simp)
  consistent := by
    intro K L sub hl f hf
    have hk := (card_le_card sub).trans hl
    rw [dif_pos hk,dif_pos hl]
    exact (consistent B t F hz hw hk hl sub f hf).symm

theorem sparse_mass :
    ((sparseLaw B t F hz hw).μ ∅).avg (fun _ => 1) = W.mass (entry (blank _ _ _)) := by
  let c := retain B t F ∅ (by simp)
  have he := Padding.total 0 hz hw (c.causal_ask (Nat.clog 2 U)) c.decreases
    (c.cover_sparse (thin B t F ∅ (by simp)) _)
  simpa only [sparseLaw,Law.avg,distribution,mul_one,dif_pos (show (∅ : Finset (Fin x.size)).card ≤ s by simp)]
    using! he

/-- Each slot uses a strictly ordered subsequence. Only interior indices
have keys. The first and last tests are the constant functions 1 and 0. -/
structure Slots (x : Requests) (q : I → ℕ) where
  positive : ∀ i, 0 < q i
  key : ∀ i, ∀ j : ℕ, 0 < j → j < q i → Fin x.size
  ordered : ∀ i j (hj : 0 < j) (hu : j+1 < q i),
    x.leftOf (key i j hj (Nat.lt_of_succ_lt hu)) (key i (j+1) (Nat.succ_pos _) hu)
  passes : I → ℕ → Prop
  down : ∀ i j k, j ≤ k → passes i k → passes i j

namespace Slots
open Classical
variable (D : Slots x q)

def read (i : I) (j : Fin (q i+1)) :=
  if h : 0 < j.val ∧ j.val < q i then some (D.key i j.val h.1 h.2) else none

def value (i : I) (j : Fin (q i+1)) (y : Fin x.size → ℕ) : ℝ :=
  if j.val = 0 then 1 else
    match D.read i j with
    | none => 0
    | some p => if D.passes i (y p) then 1 else 0

def tests : TestSystem (Fin x.size) ℕ q where
  key := D.read
  value := D.value
  depends := by
    intro i j y z he
    unfold value
    cases h : D.read i j with
    | none => rfl
    | some p => simp only [he p h]

theorem monotone (i : I) (j : Fin (q i)) (y : Fin x.size → ℕ)
    (hy : ∀ p r, x.leftOf p r → y p ≤ y r) :
    D.value i j.succ y ≤ D.value i j.castSucc y := by
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · simp [value,h0,read]
    split_ifs <;> simp
    split <;> simp
  by_cases h1 : j.val+1 < q i
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
    have he := D.down i _ _ (hy _ _ (D.ordered i j.val hpos h1))
    simp only [value,read,Fin.val_succ,Fin.val_castSucc,if_neg h0,if_neg (Nat.succ_ne_zero _),
      dif_pos (And.intro hpos hj),dif_pos (And.intro (Nat.succ_pos _) h1)]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | contradiction | tauto
  simp [value,read,h1,h0,hj,Nat.pos_of_ne_zero h0]
  split <;> simp

theorem valid : D.tests.Valid (sparseLaw B t F hz hw) where
  first := by
    intro K hk z _ i _
    simp [tests,value]
  last := by
    intro K hk z _ i u _ he
    simp [tests,value,read,he,(D.positive i).ne']
  next := by
    intro K hk
    simp only [sparseLaw,dif_pos hk]
    intro z _ i j _ _
    apply D.monotone
    exact fun p r h => x.guess_mono m _ p r h

/-- At most two neighboring pivot names per proposed label suffice.
The bound counts slots with repetitions. -/
theorem joint [Fintype I] (hcap : 2 * Fintype.card I ≤ s) :
    ∃ L : Law (Label q), moments L = D.tests.joint (sparseLaw B t F hz hw) ∧
      L.avg (fun _ => 1) = W.mass (entry (blank _ _ _)) := by
  obtain ⟨L,he,ht⟩ := D.tests.realize (D.valid B t F hz hw) hcap
  exact ⟨L,he,ht.trans (sparse_mass B t F hz hw)⟩

end Slots
end
end IntervalSums.Comparison.Pivot
