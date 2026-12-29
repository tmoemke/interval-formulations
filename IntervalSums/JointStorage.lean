/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointBundle
public import IntervalSums.NamedKey
public import IntervalSums.SignedSampling
public import IntervalSums.JointRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Storing a joint request in the physical catalogue

A raw answer includes its address. Once checked, that address needs no
separate storage. The unused slots and the invalid records receive no
mass. One record at each source can occur with the same eight raw entries.
-/
namespace IntervalSums.Upper.NamedKey
open Finset Classical Labels.Multi Labels.Multi.Joint Comparison.Pivot.Band
noncomputable section

variable {n m P r : ℕ} {Q : Type}

abbrev Answer (n m P r : ℕ) := RawEntry n m P r × Code n m

abbrev Slots (n m P r : ℕ) := RawKey.Eight n m P r × Eight n m

def writeSlots (x : Fin 8 → Option (Q × Answer n m P r)) : Slots n m P r :=
  (fun i => (x i).map (fun v => v.2.1),
   fun i => ((x i).map (fun v => v.2.2)).getD default)

def restore (key : Answer n m P r → Q) (w : Slots n m P r) (i : Fin 8) :=
  (w.1 i).map fun a => (key (a,w.2 i),a,w.2 i)

variable (key : Answer n m P r → Q)

def stored (p : Panel Q (Answer n m P r) 8) : Option (Slots n m P r) :=
  (Panel.pack p).map writeSlots

def valid (p : Panel Q (Answer n m P r) 8) : Prop :=
  ∃ K : Finset Q, K.card ≤ 8 ∧ ∃ y : K → Answer n m P r,
    p = Panel.encode 8 K y ∧ ∀ i, key (y i) = i.val

theorem restore_stored {p : Panel Q (Answer n m P r) 8} (h : valid key p) :
    (stored p).map (restore key) = Panel.pack p := by
  obtain ⟨K,hK,y,rfl,hy⟩ := h
  simp only [stored,Panel.pack,Panel.encode,dif_pos hK,Option.map_some,Option.some.injEq]
  funext i
  simp only [restore,writeSlots,Panel.slots]
  split <;> simp [hy]

theorem stored_inj {p q : Panel Q (Answer n m P r) 8}
    (hp : valid key p) (hq : valid key q) (e : stored p = stored q) : p = q := by
  apply Panel.pack_injective
  rw [← restore_stored key hp,← restore_stored key hq,e]

abbrev Source (m : ℕ) := Σ k : Fin (Full.cap m), RawRole m k

variable (F : AllocationFamily m) (H : PhysicalHeaders m)

abbrev Row (P : ℕ) (i : Source m) :=
  (RawRole.allocation F i.2).PhysicalRow P i.1 (RawRole.header H i.2)

def rowsOf (y : ∀ i, Row F H P i) : F.PhysicalRows P H :=
  fun k => (fun i => y ⟨k,.inl i⟩,fun i => y ⟨k,.inr (.inl i)⟩,
    fun t l => y ⟨k,.inr (.inr (t,l))⟩)

theorem rowsOf_inj : Function.Injective (rowsOf (P := P) F H) := by
  intro u v e
  funext i
  rcases i with ⟨k,i|i|⟨t,l⟩⟩
  · exact congrArg (fun z : F.PhysicalRows P H => (z k).1 i) e
  · exact congrArg (fun z : F.PhysicalRows P H => (z k).2.1 i) e
  exact congrArg (fun z : F.PhysicalRows P H => (z k).2.2 t l) e

abbrev Records (n P r : ℕ) (Q : Type) := Panel Q (Answer n m P r) 8 ×
    (∀ i, Option (Row F H P i))

abbrev Compact (n P r : ℕ) := Slots n m P r × F.PhysicalRows P H

def supported (p : Records F H n P r Q) :=
  valid key p.1 ∧ ∀ i, ∃ u, p.2 i = some u

def write (p : {p : Records F H n P r Q // supported key F H p}) : Compact F H n P r :=
  ((stored p.val.1).getD default,rowsOf F H (fun i => (p.property.2 i).choose))

theorem stored_some {p : Panel Q (Answer n m P r) 8} (h : valid key p) :
    stored p = some ((stored p).getD default) := by
  obtain ⟨K,hK,y,rfl,_⟩ := h
  simp [stored,Panel.encode,hK,Panel.pack]

theorem write_inj : Function.Injective (write key F H) := by
  intro u v e
  apply Subtype.ext
  apply Prod.ext
  · apply stored_inj key u.property.1 v.property.1
    rw [stored_some key u.property.1,stored_some key v.property.1]
    exact congrArg some (congrArg Prod.fst e)
  have he : (fun i => (u.property.2 i).choose) = (fun i => (v.property.2 i).choose) :=
    rowsOf_inj (P := P) F H (congrArg Prod.snd e)
  funext i
  rw [(u.property.2 i).choose_spec,(v.property.2 i).choose_spec,congrFun he i]

variable {Ω : Type} (M : Ω → Records F H n P r Q → ℝ)

/-- Only actual rows are LP coordinates. All invalid indices in an
experiment are interpreted as zero, independently of the signed weights. -/
def store (ω : Ω) (c : Compact F H n P r) : ℝ :=
  if h : ∃ p, write key F H p = c then M ω h.choose.val else 0

theorem store_at (ω : Ω) (p : Records F H n P r Q) (hp : supported key F H p) :
    store key F H M ω (write key F H ⟨p,hp⟩) = M ω p := by
  unfold store
  split
  · rename_i h
    rw [write_inj key F H h.choose_spec]
  · rename_i h
    exact (h ⟨_,rfl⟩).elim

theorem store_nonneg (hm : ∀ ω p, 0 ≤ M ω p) (ω : Ω) (c : Compact F H n P r) :
    0 ≤ store key F H M ω c := by
  unfold store
  split
  · exact hm _ _
  exact le_rfl

theorem observable [Fintype Ω] (hm : ∀ ω p, 0 < M ω p → supported key F H p)
    (hn : ∀ ω p, 0 ≤ M ω p) (p : Records F H n P r Q) :
    Signed.Observable (store key F H M) (fun ω => M ω p) := by
  by_cases hp : supported key F H p
  · simp_rw [← store_at key F H M _ p hp]
    exact Signed.Observable.entry _ _
  have h (ω : Ω) : M ω p = 0 := le_antisymm (le_of_not_gt (mt (hm ω p) hp)) (hn ω p)
  simp_rw [h]
  exact Signed.Observable.zero _

end
end IntervalSums.Upper.NamedKey
