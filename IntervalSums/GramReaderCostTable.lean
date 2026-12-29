/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramCapacity
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Materializing the transition tables

An entry is indexed by the kind of transition, its tuple (if any), the
parent state and the zero, one or two child states. Each table carries a
setup charge, a charge for the computation of each value, and one write
per cell. The lookup implementation is the same linear scan as in the
Gram dynamic program. In particular it requires no hash table assumption.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Enumerate Flow.TreeGram Finset
set_option synthInstance.maxSize 65536

variable {T Q : Type} {B d v u w : ℕ}

abbrev Address (T Q : Type) := Q ⊕ (T × Q) ⊕ (T × Q × Q) ⊕ (T × Q × Q × Q)

def value (A : Automaton T Q) : Address T Q → ℚ
  | .inl q => A.final q
  | .inr (.inl (t,q)) => A.leaf t q
  | .inr (.inr (.inl (t,q,i))) => A.unary t q i
  | .inr (.inr (.inr (t,q,i,j))) => A.split t q i j

theorem value_bound {A : Automaton T Q} (h : Weights A d v) (a : Address T Q) :
    Bound d 1 v (value A a) := by
  rcases a with q | (⟨t,q⟩ | (⟨t,q,i⟩ | ⟨t,q,i,j⟩))
  · exact h.final _
  · exact h.leaf ..
  · exact h.unary ..
  · exact h.split ..

variable [Fintype T] [Fintype Q] (A : Automaton T Q) (visits : ℕ)

def store : Table (Address T Q) :=
  Table.write (visits+1) fun a => ⟨value A a,visits⟩

theorem store_ops :
    (store A visits).ops = visits + 1 + (Fintype.card (Address T Q) * (visits + 1)) := by
  rw [store,Table.write_ops,Work.sum_ops,Nat.mul_succ]
  simp only [sum_const,card_univ,smul_eq_mul]

variable [DecidableEq T] [DecidableEq Q]

def fetch : Automaton T Q where
  final q := ((store A visits).read (.inl q)).val
  leaf t q := ((store A visits).read (.inr (.inl (t,q)))).val
  unary t q i := ((store A visits).read (.inr (.inr (.inl (t,q,i))))).val
  split t q i j := ((store A visits).read (.inr (.inr (.inr (t,q,i,j))))).val

theorem fetch_eq : fetch A visits = A := by
  simp only [fetch,store,Table.read_write,value]

theorem store_fits (h : Weights A d (2^v)) (hd : 0 < d) (hb : d ≤ 2^v)
    (hv : v ≤ w) (a : Address T Q) : Fits w (((store A visits).read a).val) := by
  rw [store,Table.read_write]
  obtain ⟨hn,hu⟩ := (value_bound h a).reduced hd
  rw [pow_one] at hu
  have hw : 2^v ≤ 2^w := Nat.pow_le_pow_right (by decide) hv
  exact ⟨hn.trans hw,hu.trans (hb.trans hw)⟩

theorem read_ops (a : Address T Q) :
    ((store A visits).read a).ops ≤ 2 * (store A visits).ops := by
  rw [store_ops]
  apply Nat.mul_le_mul_left
  simp only [store, Table.write, Multiset.card_map]
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos visits)).trans (Nat.le_add_left _ _)

omit [DecidableEq T] [DecidableEq Q] in
theorem store_within (hB : 2 ≤ B) (ht : Within B (Fintype.card T) 104)
    (hs : Within B (Fintype.card Q) (u+1)) (hv : Within B visits v) :
    Within B (store A visits).ops (330 + 7*u + 2*v) := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have he := hv.add hB h₁
  have hc : Within B (Fintype.card (Address T Q)) (322 + 7*u) := by
    simp only [Address,Fintype.card_sum,Fintype.card_prod]
    exact Within.raise hB (hs.add hB ((ht.mul hs).add hB
      ((ht.mul (hs.mul hs)).add hB (ht.mul (hs.mul (hs.mul hs)))))) (by omega)
  rw [store_ops]
  exact Within.raise hB (he.add hB (hc.mul he)) (by omega)

end IntervalSums.Signed.Gram.ReaderCost
