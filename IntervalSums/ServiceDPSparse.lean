/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceDPDeps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From sparse balance columns to a maximizer on four tapes

The source-dependent fields of each production are its height, signed
price and list of visible output identifiers. Root flags and ordered
child addresses are recovered from the same tables as for the LP.
-/
namespace IntervalSums.ServiceDP
open CutCommonWord Adaptive.Cap Machine
noncomputable section

variable {S T A D : Type} {Γ : Grammar S T A}

structure Source (d : Data Γ D) where
  roots : List S
  root_iff : ∀ s, s ∈ roots ↔ Γ.root s
  rule : T → Tape
  letter : A → Tape

def Data.value (d : Data Γ D) (t : T) : Tape :=
  Frame.encode (field (Γ.height (Γ.src t)))
    (Frame.encode (ratField (d.price t)) (table d.name (d.outputs t)))

def Source.tape {d : Data Γ D} (s : Source d) :=
  Frame.encode (table d.key d.states.data) (Frame.encode (table d.key s.roots)
    (table (Listing.column Γ d.key s.rule s.letter d.value) d.rules))

variable {ι : Type} {R m : ι → ℕ} {x : ι → Tape} {U V E W : ι → Type}
    {G : (i : ι) → Grammar (U i) (V i) (E i)}
    {δ : (i : ι) → Data (G i) (W i)}
    {σ : (i : ι) → Source (δ i)}

theorem root_pt {t : (i : ι) → V i} (hr : PT R x (fun i => table (δ i).key (σ i).roots))
    (hk : PT R x (fun i => (δ i).key ((G i).src (t i)))) :
    PT R x (fun i => [(δ i).program.accepts (t i)]) := by
  have hn := hr.notMemRows (a := fun i => (G i).src (t i)) hk (fun i => (δ i).inj)
  apply (hn.ite (PT.const hr.input [false]) (PT.const hr.input [true])).eq
  intro i
  have he := (σ i).root_iff ((G i).src (t i))
  have ha : (δ i).program.accepts (t i) = true ↔ (G i).root ((G i).src (t i)) :=
    @decide_eq_true_iff _ ((δ i).program.root _)
  by_cases h : (G i).src (t i) ∈ (σ i).roots
  · simp [ScalePT.bit_true,h,ha.mpr (he.mp h)]
  · have hh : (δ i).program.accepts (t i) = false :=
      Bool.eq_false_iff.mpr (fun e => h (he.mpr (ha.mp e)))
    simp [ScalePT.bit_true,h,hh]

theorem prepare_pt (h : PT R x (fun i => (σ i).tape)) :
    PT R x (fun i => (δ i).input) := by
  unfold Source.tape at h
  have hc := h.right.right
  let l := fun i => (δ i).rules
  let ix := fun j : StepIndex l => j.1
  have z := hc.localInput
  have roots := z.right.comp (h.right.left.pull ix)
  have col := z.left
  unfold Listing.column Data.value at col
  have src := col.right.right.left
  have flag := root_pt (σ := fun j => σ (ix j)) (t := record l) roots src
  have deps := deps_pt (children_pt col.right.right.right) src
  have value := col.right.left
  have payload := src.pair (flag.pair (value.right.left.pair (value.right.right.pair deps)))
  exact h.left.pair (hc.tabulate (fun i => (δ i).program.rule) (value.left.pair payload))

theorem sparse_pt (h : PT R x (fun i => (σ i).tape)) (hm : Bound R m)
    (hb : ∀ i, ShortTrees (G i) (m i)) : PT R x (fun i => (δ i).output) :=
  solve_pt (prepare_pt h) hm hb

end
end IntervalSums.ServiceDP
