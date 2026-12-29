/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSchedule
public import IntervalSums.MachineRootLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# All Gram tables and the LP on a single machine

The input format is the expanded tensor transition list, with one
copy per depth, a table of zeros and the final instructions. A label
pair identifies one product automaton. Its entries occupy a subset of
a single common table. The order of that table need not group related
entries, since every read is by its compiled position.
-/
namespace IntervalSums.Machine.AllGram
open Signed Signed.Gram Flow Flow.TreeGram
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

abbrev Index (S : Type) {L : Type} (Q : L → Type) :=
  Σ i : L, Σ j : L, S × Q i × Q j

variable {S T C D : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T)
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i j, Input (Q i × Q j)) (keys : List (Signed.Fields C D))

def place (i j : Signed.Fields C D) (p : S × Q i × Q j) : Index S Q := ⟨i,j,p⟩

def jobs : Index S Q → List (Tensor.Job (Index S Q))
  | ⟨i,j,s,q⟩ => Tensor.jobs G ((A i).tensor (A j)) (place i j) ts (qs i j) s q

def value (d : Nat) : Index S Q → Rat
  | ⟨i,j,p⟩ => ((table G ((A i).tensor (A j)) d).read p).val

theorem initial : value G A 0 = fun _ => 0 := by
  funext x
  obtain ⟨i,j,p⟩ := x
  exact Table.read_empty p

theorem next (d : Nat) (x : Index S Q) :
    Triple.total ((jobs G A ts qs x).map (Tensor.args (value G A d))) =
      value G A (d+1) x := by
  obtain ⟨i,j,s,q⟩ := x
  exact Tensor.update_eq G ((A i).tensor (A j)) (place i j) ts (qs i j) s q d
    (value G A d) (fun _ => rfl)

variable [DecidablePred G.root]

def finish : Script.Code (Index S Q) :=
  Script.emit (unary keys.length) ++ keys.flatMap fun i => keys.flatMap fun j =>
    Tensor.root G ((A j).tensor (A i)) (place j i) ss (qs j i)

theorem finish_eq :
    Script.render (value G A (Fintype.card S)) (finish G A ss qs keys) =
      GramDot.source G A ss qs keys := by
  simp only [finish, Script.render_append, Script.render_emit, Script.render_flatMap,
    GramDot.source, RootSums.input, Batch.input, GramDot.operands, List.flatMap_assoc,
    List.flatMap_map]
  apply congrArg (unary keys.length ++ ·)
  congr 1
  funext i
  congr 1
  funext j
  exact Tensor.root_eq G ((A j).tensor (A i)) (place j i) ss (qs j i) _
    (value G A (Fintype.card S)) (fun _ => rfl)

variable (o : Input (Index S Q))

def Width (w : ℕ) := ∀ i j k {x : ℚ},
  Intermediate G ((A i).tensor (A j)) k x → Fits w x

theorem stored_of_width {w : ℕ} (h : Width G A w) (k : ℕ) :
    (Script.data o (value G A k)).length ≤ o.data.length * (4*w+7) := by
  have he (x : Index S Q) : Fits w (value G A k x) := by
    obtain ⟨i,j,p⟩ := x
    exact h i j k (.read p)
  unfold Script.data
  induction o.data with
  | nil => simp [Lookup.cells]
  | cons x xs ih =>
    rw [List.map_cons, Lookup.cells, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.succ_mul, Nat.add_comm _ (4*w+7)]
    exact Nat.add_le_add (fits_length (he x)) ih

theorem stored {d b N r : ℕ} (h : ∀ i, Data G (A i) d b) (c : Capacity G N)
    (hr : b ≤ 2^r) (k : ℕ) :
    (Script.data o (value G A k)).length ≤ o.data.length * (4*(8*r*(N+1))+7) :=
  stored_of_width G A o (fun i j l _ => entry_intermediate_fits (h i) (h j) c hr l) k

variable [DecidableEq C] [DecidableEq D]

def input : Tape :=
  Schedule.input o (Schedule.step o (jobs G A ts qs)) (finish G A ss qs keys)
    (Fintype.card S) (Script.data o (fun _ => 0))

def time (w : ℕ) :=
  2 * Schedule.cost (Fintype.card S)
    (Script.bits o (Schedule.step o (jobs G A ts qs))).length
    (Script.bits o (finish G A ss qs keys)).length (o.data.length * (4*w+7))

/-- The transition stream has no dependence on the depth-specific values. -/
theorem computes_of_width {w : ℕ} (hw : Width G A w) (hn : keys.Nodup) :
    Assemble.Computes Schedule.program (time G A ts ss qs keys o w)
      (input G A ts ss qs keys o) (Blocks.encode keys (row (treeMatrix G A))) := by
  have ht := Schedule.run o (jobs G A ts qs) (finish G A ss qs keys) (value G A)
    (Fintype.card S) (o.data.length * (4*w+7))
    (fun k _ => next G A ts qs k) (fun k _ => stored_of_width G A o hw k)
    keys.length (GramDot.operands G A ss qs keys) (GramDot.count_operands ..)
    (finish_eq G A ss qs keys)
  rw [initial, RootSums.output, GramDot.values, Blocks.generated keys _ hn] at ht
  exact Assemble.realize ht

theorem computes {d b N r : ℕ} (h : ∀ i, Data G (A i) d b) (c : Capacity G N)
    (hr : b ≤ 2^r) (hn : keys.Nodup) :
    Assemble.Computes Schedule.program (time G A ts ss qs keys o (8*r*(N+1)))
      (input G A ts ss qs keys o) (Blocks.encode keys (row (treeMatrix G A))) :=
  computes_of_width G A ts ss qs keys o
    (fun i j l _ => entry_intermediate_fits (h i) (h j) c hr l) hn

end IntervalSums.Machine.AllGram
