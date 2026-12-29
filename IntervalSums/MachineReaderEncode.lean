/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderPlan
public import IntervalSums.MachineNamedGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Encoding individual reader tables

Give each state its position in its own enumeration, prefixed with the
number of the reader. A transition table has one row for each label
and choice of zero, one or two child states.
-/
namespace IntervalSums.Machine.ReaderData
open Enumerate (Input)
open Flow Flow.TreeGram

def prodOrder {α β : Type} (x : Input α) (y : Input β) : Input (α × β) where
  data := x.data ×ˢ y.data
  nodup := x.nodup.product y.nodup
  complete _ := List.mem_product.mpr ⟨x.complete _,y.complete _⟩

def optOrder {α : Type} (x : Input α) : Input (Option α) where
  data := none :: x.data.map some
  nodup := List.nodup_cons.mpr ⟨by simp,x.nodup.map (Option.some_injective _)⟩
  complete v := by
    cases v with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (x.complete a))

def sigmaOrder {α : Type} {β : α → Type} (x : Input α) (y : ∀ a, Input (β a)) :
    Input ((a : α) × β a) where
  data := x.data.sigma (fun i => (y i).data)
  nodup := x.nodup.sigma (fun i => (y i).nodup)
  complete v := List.mem_sigma.mpr ⟨x.complete _,(y v.1).complete _⟩

theorem frame_inj {a b x y : Tape} (h : Frame.encode a x = Frame.encode b y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | nil => cases b <;> simp [Frame.encode] at h ⊢; exact h
  | cons c a ih =>
    cases b with
    | nil => simp [Frame.encode] at h
    | cons d b =>
      simp only [Frame.encode,List.cons.injEq,true_and] at h
      obtain ⟨rfl,h⟩ := h
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

def number {α : Type} [DecidableEq α] (l : Input α) (a : α) := ticks (l.data.idxOf a)

theorem number_inj {α : Type} [DecidableEq α] (l : Input α) :
    Function.Injective (number l) := by
  intro a b h
  have he := congrArg List.length h
  simp only [number,length_ticks] at he
  have e := List.getElem?_idxOf (l.complete a)
  rw [he,List.getElem?_idxOf (l.complete b)] at e
  exact Option.some.inj e.symm

theorem child_inj {a b : Option Tape} (h : Named.child a = Named.child b) : a = b := by
  obtain ⟨he,hv⟩ := frame_inj h
  cases a <;> cases b <;> simp_all

theorem unique_sum {α : Type} (e : α → Tape) (f : α → Rat) (he : Function.Injective e)
    (a : α) (l : List α) (hl : l.Nodup) (ha : a ∈ l) :
    (l.map (fun v => if e v == e a then f v else 0)).sum = f a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · have hnil : (l.map (fun v => if e v == e a then f v else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        have hn : e v ≠ e a := fun e => hl.1 (he e ▸ hv)
        simp [hn]
      rw [hnil]
      simp
    · have hn : e b ≠ e a := fun e => hl.1 ((he e).symm ▸ h)
      rw [ih hl.2 h]
      simp [hn]

variable {T Q : Type} [DecidableEq T] (ts : Input T) (qs : Input Q) (stamp : Q → Tape)

abbrev Request (T Q : Type) := T × Option Q × Option Q

def requests := prodOrder ts (prodOrder (optOrder qs) (optOrder qs))

def address (v : Request T Q) :=
  key (number ts v.1) (v.2.1.map stamp) (v.2.2.map stamp)

def weight (A : Automaton T Q) (q : Q) : Request T Q → Rat
  | (t,none,none) => A.leaf t q
  | (t,none,some a) => A.unary t q a
  | (t,some a,some b) => A.split t q a b
  | (_,some _,none) => 0

def encodeVertex (A : Automaton T Q) (q : Q) : Vertex :=
  ⟨stamp q,A.final q,(requests ts qs).data.map (fun v => (address ts stamp v,weight A q v))⟩

theorem read_entry (hs : Function.Injective stamp) (A : Automaton T Q) (q : Q)
    (v : Request T Q) :
    find (encodeVertex ts qs stamp A q) (address ts stamp v) = weight A q v := by
  have he : Function.Injective (address ts stamp) := by
    rintro ⟨t,a,b⟩ ⟨t',a',b'⟩ e
    obtain ⟨ht,h⟩ := frame_inj e
    obtain ⟨ha,hb⟩ := frame_inj h
    have hi : Function.Injective (Option.map stamp) := by
      intro c d h
      cases c <;> cases d <;> simp_all [hs.eq_iff]
    exact Prod.ext (number_inj ts ht) (Prod.ext (hi (child_inj ha)) (hi (child_inj hb)))
  simp only [find,encodeVertex,List.map_map,Function.comp_def]
  exact unique_sum _ _ he v _ (requests ts qs).nodup ((requests ts qs).complete v)

end IntervalSums.Machine.ReaderData
