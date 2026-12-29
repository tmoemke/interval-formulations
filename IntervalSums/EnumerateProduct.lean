/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Enumerate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Constructive dependent products and costs per output
-/
namespace IntervalSums.Enumeration

variable {α β : Type} {a : Enumeration α} {b : Enumeration β} {k l : ℕ}

def nil (A : Fin 0 → Type) : Enumeration (∀ i, A i) where
  entries := [fun i => Fin.elim0 i]
  visits := 1
  nodup := by simp
  listed := fun _ => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)

private def cons {n : ℕ} (A : Fin (n+1) → Type)
    (x : A 0 × (∀ i : Fin n, A i.succ)) : (∀ i, A i) :=
  Fin.cons x.1 x.2

private theorem bijective {n : ℕ} (A : Fin (n+1) → Type) :
    Function.Bijective (cons A) := by
  constructor
  · intro p q h
    exact Prod.ext_iff.mpr (Fin.cons_inj.mp h)
  intro x
  exact ⟨(x 0, Fin.tail x), Fin.cons_self_tail x⟩

def pi : {n : ℕ} → {A : Fin n → Type} → (∀ i, Enumeration (A i)) → Enumeration (∀ i, A i)
  | 0, A, _ => nil A
  | _+1, A, f => ((f 0).prod (pi (fun i => f i.succ))).map (cons A) (bijective A)

/-- A bound on total visits divided by the number of outputs.
Nonempty factors ensure that no partial product exceeds the final size. -/
structure Bounded (a : Enumeration α) (k : ℕ) : Prop where
  pos : 0 < a.entries.length
  cost : a.visits ≤ k * a.entries.length

namespace Bounded

theorem mono (ha : a.Bounded k) (hle : k ≤ l) : a.Bounded l :=
  ⟨ha.pos,ha.cost.trans (Nat.mul_le_mul_right _ hle)⟩

theorem fins {n : ℕ} (hn : 0 < n) : (fins n).Bounded 1 := by
  constructor <;> simp [Enumeration.fins,hn]

theorem bools : Enumeration.bools.Bounded 1 := by
  constructor <;> decide

theorem prod (ha : a.Bounded k) (hb : b.Bounded l) :
    (a.prod b).Bounded (k+l+1) := by
  have hx := ha.cost.trans (Nat.mul_le_mul_left k (Nat.le_mul_of_pos_right _ hb.pos))
  have hy := hb.cost.trans (Nat.mul_le_mul_left l (Nat.le_mul_of_pos_left _ ha.pos))
  constructor
  · simpa only [Enumeration.prod,List.length_product] using Nat.mul_pos ha.pos hb.pos
  simp only [Enumeration.prod,List.length_product,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.add_le_add hx hy) _

theorem map (ha : a.Bounded k) (f : α → β) (hf : Function.Bijective f) :
    (a.map f hf).Bounded (k+1) := by
  constructor
  · simpa only [Enumeration.map,List.length_map] using ha.pos
  simp only [Enumeration.map,List.length_map,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right ha.cost _

theorem option (ha : a.Bounded k) : a.option.Bounded (k+1) := by
  constructor
  · exact Nat.succ_pos _
  simp only [Enumeration.option,List.length_cons,List.length_map,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,Nat.mul_one]
  have := ha.cost
  omega

theorem pi {n : ℕ} {A : Fin n → Type} {f : ∀ i, Enumeration (A i)}
    (hf : ∀ i, (f i).Bounded k) : (Enumeration.pi f).Bounded (1+n*(k+2)) := by
  induction n with
  | zero =>
    rw [Enumeration.pi]
    constructor <;> simp [nil]
  | succ n ih =>
    rw [Enumeration.pi]
    have ht := ih (A := fun i => A i.succ) (f := fun i => f i.succ) (fun i => hf i.succ)
    exact (((hf 0).prod ht).map _ _).mono (by rw [Nat.succ_mul]; omega)

end Bounded
end IntervalSums.Enumeration
