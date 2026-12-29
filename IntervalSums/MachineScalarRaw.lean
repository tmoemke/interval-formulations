/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleAll

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar optimization from rational data

The tape contains named states and letters, endpoint and transition
tests, positional contributions and linear costs, the accuracy, named
query scales, and address rows with their weights, cuts and score
descriptions. The order of the address rows is their index. A score
description may occur more than once.
-/

namespace IntervalSums.Machine.ScalarRaw
open Enumerate (Input)

structure Request (S A I Z : Type) (n : Nat) where
  P : Instance n A S I Z
  d : Enumerate.Data P
  ε : ℚ
  w : Z → ℚ
  c : Fin n → A → ℚ
  ss : Input S
  aa : Input A
  qs : Input I
  zs : Input Z
  sk : S → Tape
  ak : A → Tape
  key : I → Tape
  code : Z → Tape
  sk_inj : Function.Injective sk
  ak_inj : Function.Injective ak
  key_inj : Function.Injective key
  hn : 0 < n
  he : 0 < ε
  h1 : ε ≤ 1

namespace Request
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n)

noncomputable def ends :=
  Frame.encode (assoc p.sk (fun s => [ScalePT.bit (p.P.initial s)]) p.ss.data)
    (assoc p.sk (fun s => [ScalePT.bit (p.P.final s)]) p.ss.data)

noncomputable def transitions :=
  table (fun j => assoc p.sk (fun s => assoc p.ak (fun a =>
    assoc p.sk (fun t => [ScalePT.bit (p.P.transition j s a t)]) p.ss.data)
      p.aa.data) p.ss.data) (List.finRange n)

def amounts :=
  table (fun j => assoc p.ak (fun a => Frame.encode
    (ratField (p.d.contribution j a)) (ratField (p.c j a))) p.aa.data) (List.finRange n)

def scores := Frame.encode (ScalePT.queries p.d p.key p.qs)
  (Frame.encode (ScalePT.addresses p.d p.key p.w p.zs) (table p.code p.zs.data))

noncomputable def graph := Frame.encode (table p.sk p.ss.data)
  (Frame.encode (table p.ak p.aa.data) (Frame.encode p.ends p.transitions))

noncomputable def input :=
  Frame.encode (field n) (Frame.encode (ratField p.ε)
    (Frame.encode p.graph (Frame.encode p.amounts p.scores)))

def cache := p.d.table p.ε p.qs

def units := p.d.units p.ε p.qs

def fees [Fintype I] [Nonempty I] := p.d.prices p.ε p.qs p.hn p.he p.h1 p.w

end Request

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

def Evaluates (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) :=
  ScalePT.Evaluates (fun i => (p i).d.score) (fun i => (p i).code)

theorem horizon (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => field (n i)) := h.left

theorem accuracy (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ratField (p i).ε) := h.right.left

theorem graph (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).graph) := h.right.right.left

theorem amounts (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).amounts) := h.right.right.right.left

theorem scores (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).scores) := h.right.right.right.right

theorem length (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (n i)) := by
  have v := amounts h
  unfold Request.amounts at v
  exact v.size.eq (fun i => by rw [List.length_finRange])

theorem states (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (p i).sk (p i).ss.data) := (graph h).left

theorem letters (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (p i).ak (p i).aa.data) := (graph h).right.left

theorem ends (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).ends) := (graph h).right.right.left

theorem transitions (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).transitions) := (graph h).right.right.right

end IntervalSums.Machine.ScalarRaw
