/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleShift
public import IntervalSums.MachineSingleSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Numbering the Gram coordinates

The first coordinate is normalization, followed by the auxiliary
packet coordinates, the shift inequalities, the letter indicators
and the reported scores.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

section
variable {A C Z : Type} {n H K : ℕ}

def finOrder (n : ℕ) : Input (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange _,fun _ => List.mem_finRange _⟩

def keys (n H K : ℕ) (as : Input A) (cs : Input C) (zs : Input Z) :
    Input (Grammar.Index C A Z n H K) :=
  optOrder (sumOrder
    (sumOrder cs (prodOrder (finOrder (n+1)) (prodOrder (finOrder (H+2))
      (prodOrder flags (finOrder K)))))
    (sumOrder (prodOrder (finOrder n) as) zs))

def code (ak : A → Tape) (ck : C → Tape) (zk : Z → Tape) :
    Grammar.Index C A Z n H K → Tape :=
  Catalog.opt (sumKey (sumKey ck shiftName) (sumKey (pairKey Catalog.fin ak) zk))

theorem code_inj {ak : A → Tape} {ck : C → Tape} {zk : Z → Tape}
    (ha : Function.Injective ak) (hc : Function.Injective ck) (hz : Function.Injective zk) :
    Function.Injective (code (n := n) (H := H) (K := K) ak ck zk) := by
  apply Catalog.opt_inj
  exact sum_inj (sum_inj hc (Catalog.pair_inj Catalog.fin_inj (Catalog.pair_inj Catalog.fin_inj
    (Catalog.pair_inj (fun _ _ h => (List.cons.inj h).1) Catalog.fin_inj))))
      (sum_inj (Catalog.pair_inj Catalog.fin_inj ha) hz)
end

variable {as : (i : ι) → Input (A i)} {cs : (i : ι) → Input (C i)}
    {zs : (i : ι) → Input (Z i)} {ck : (i : ι) → C i → Tape}
    {zk : (i : ι) → Z i → Tape}

open Words.Dimensions

theorem keys_pt (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hK : PT R x (fun i => ticks (K i)))
    (ha : PT R x (fun i => table (ak i) (as i).data))
    (hc : PT R x (fun i => table (ck i) (cs i).data))
    (hz : PT R x (fun i => table (zk i) (zs i).data)) :
    PT R x (fun i => table (code (ak i) (ck i) (zk i))
      (keys (n i) (H i) (K i) (as i) (cs i) (zs i)).data) := by
  have a := (tick_add hn (b := fun _ => 1) (PT.const hn.input _)).finRows
  have b := (tick_add hH (b := fun _ => 2) (PT.const hn.input _)).finRows
  have f : PT R x (fun _ => table (fun d => [d]) flags.data) := PT.const hn.input _
  have j : PT R x (fun i => table (shiftName (n := n i) (H := H i) (K := K i))
      (prodOrder (finOrder (n i+1)) (prodOrder (finOrder (H i+2))
        (prodOrder flags (finOrder (K i))))).data) :=
    a.depProduct (b.depProduct (f.depProduct hK.finRows))
  exact (sumRows (sumRows hc j) (sumRows (ts := fun i => prodOrder (finOrder (n i)) (as i))
    (hn.finRows.depProduct ha) hz)).optionRows

end IntervalSums.Machine.Single
