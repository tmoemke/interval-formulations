/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPTuples

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Numbering the references in a grammar production

Unary transitions use the second child port in the reader table. In
the turn annotation the same child is stored in the first field.
-/
namespace IntervalSums.Machine.LPPT
open Enumerate (Input)
open TurnRead (rules)
open ReaderData

section
variable {S T : Type} [DecidableEq S] [DecidableEq T]
def ports (l : Input S) : Flow.Branch S → Tape
  | .leaf => Frame.encode (Named.child none) (Named.child none)
  | .unary u => Frame.encode (Named.child none) (Named.child (some (number l u)))
  | .split u v => Frame.encode (Named.child (some (number l u))) (Named.child (some (number l v)))

theorem rule_eq (G : Flow.System S T) (ts : Input T) (ss : Input S) (t : T) :
    rule (toRule G ts ss t) =
      Frame.encode (number ts t) (Frame.encode (number ss (G.src t)) (ports ss (G.kids t))) := by
  unfold toRule
  cases G.kids t <;> rfl
end

variable {ι : Type} {R n H D k : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {vs : (i : ι) → Input (Decorated.State (n i) (H i) (D i) (S i) (Fin (2^k i)))}
    {ts : (i : ι) → Input (Decorated.Tuple (P i) (X i) (δ i) (H i) (D i) (rules (k i)))}
    [∀ i, DecidableEq (Decorated.State (n i) (H i) (D i) (S i) (Fin (2^k i)))]
    [∀ i, DecidableEq (Decorated.Tuple (P i) (X i) (δ i) (H i) (D i) (rules (k i)))]

theorem ports_pt
    {b : (i : ι) → Flow.Branch (Ordinary.State (n i) (H i) (D i) (S i))}
    {a c : (i : ι) → Option (Fin (2^k i))}
    (he : ∀ i, Function.Injective (e i))
    (hv : PT R x (fun i => table (source (e i)) (vs i).data))
    (hb : PT R x (fun i => Catalog.branch (Catalog.state (e i)) (b i)))
    (ha : PT R x (fun i => Catalog.opt Catalog.fin (a i)))
    (hc : PT R x (fun i => Catalog.opt Catalog.fin (c i))) :
    PT R x (fun i => ports (vs i) (Decorated.pair (a i) (c i) (b i))) := by
  have none := PT.const hv.input (Named.child none)
  apply hb.byBranch
  · intro κ ix eq
    exact ((none.pair none).pull ix).eq (fun j => by dsimp only [Function.comp_apply]; rw [eq]; rfl)
  · intro κ ix u eq hu
    have q := (hv.pull ix).number (v := fun j => (u j,a (ix j)))
      (hu.pair (ha.pull ix)) (fun j => source_inj (he (ix j)))
    exact ((none.pull ix).pair (some_pt q)).eq (fun j => by dsimp only [Function.comp_apply]; rw [eq]; rfl)
  · intro κ ix u v eq hu hw
    have q := (hv.pull ix).number (v := fun j => (u j,a (ix j)))
      (hu.pair (ha.pull ix)) (fun j => source_inj (he (ix j)))
    have r := (hv.pull ix).number (v := fun j => (v j,c (ix j)))
      (hw.pair (hc.pull ix)) (fun j => source_inj (he (ix j)))
    exact ((some_pt q).pair (some_pt r)).eq (fun j => by dsimp only [Function.comp_apply]; rw [eq]; rfl)

theorem rule_pt {t : (i : ι) → Decorated.Tuple (P i) (X i) (δ i) (H i) (D i) (rules (k i))}
    (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (hv : PT R x (fun i => table (source (e i)) (vs i).data))
    (ht : PT R x (fun i => table (tuple (e i) (f i)) (ts i).data))
    (h : PT R x (fun i => tuple (e i) (f i) (t i))) :
    PT R x (fun i => rule (toRule
      (Decorated.grammar (P i) (X i) (δ i) (H i) (D i) (rules (k i))) (ts i) (vs i) (t i))) := by
  have num := ht.number h (fun i => tuple_inj (he i) (hf i))
  unfold tuple candidate Catalog.base pairKey at h
  have src := hv.number (v := fun i => Decorated.src (t i))
    (h.left.left.pair h.right.left) (fun i => source_inj (he i))
  have kids := ports_pt he hv h.left.right.right h.right.right.left h.right.right.right
  exact (num.pair (src.pair kids)).eq (fun i => by rw [rule_eq]; rfl)

theorem rules_pt (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (hv : PT R x (fun i => table (source (e i)) (vs i).data))
    (ht : PT R x (fun i => table (tuple (e i) (f i)) (ts i).data)) :
    PT R x (fun i => table rule ((ts i).data.map (toRule
      (Decorated.grammar (P i) (X i) (δ i) (H i) (D i) (rules (k i))) (ts i) (vs i)))) := by
  let ix := fun j : StepIndex (fun i => (ts i).data) => j.1
  have z := ht.localInput
  exact ht.mapRows (f := fun _ => rule) _ (rule_pt (fun j => he (ix j)) (fun j => hf (ix j))
    (z.right.comp (hv.pull ix)) (z.right.comp (ht.pull ix)) z.left)

end IntervalSums.Machine.LPPT
