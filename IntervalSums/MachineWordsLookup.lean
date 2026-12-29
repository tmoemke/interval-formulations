/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsGenerate
public import IntervalSums.MachineAddressPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Access to an expanded list of counters

The same scan can select the coordinate, cut, candidate, and query.
All positions are charged, including repeated visits to earlier rows.
Symbolic keys may be supplied separately from the table they index.
-/
namespace IntervalSums.Machine

section Generic

variable {ι : Type} {R j : ι → ℕ} {x : ι → Tape} {A : ι → Type}
  {l : (i : ι) → List (A i)} {e key : (i : ι) → A i → Tape}
  {v : (i : ι) → A i}

theorem PT.nth (h : PT R x (fun i => table (e i) (l i))) (g : PT R x (fun i => ticks (j i)))
    (hv : ∀ i, (l i)[j i]? = some (v i)) :
    PT R x (fun i => e i (v i)) := by
  let idx := fun s : (i : ι) × Fin (j i) => s.1
  let state := fun i k => table (e i) ((l i).drop k)
  have he (i) := List.getElem?_eq_some_iff.mp (hv i)
  have hs : Short (fun s => R (idx s)) (fun s => state s.1 s.2.val) :=
    (h.output.pull idx).mono (fun s => table_drop _ _ _)
  have hl (s : (i : ι) × Fin (j i)) : s.2.val < (l s.1).length :=
    Nat.lt_trans s.2.isLt (he s.1).choose
  have step := (PT.id hs).eq (z := fun s => Frame.encode
    (e s.1 ((l s.1)[s.2.val]'(hl s))) (state s.1 (s.2.val+1)))
    (fun s => by unfold state; rw [List.drop_eq_getElem_cons (hl s)]; rfl)
  have r := g.iter state (h.eq (by intro; simp only [state,List.drop_zero])) step.right
  exact (r.eq (z := fun i => Frame.encode (e i (v i)) (state i (j i+1))) (fun i => by
    unfold state
    rw [List.drop_eq_getElem_cons (he i).choose, (he i).choose_spec]
    rfl)).left

theorem PT.indirect (h : PT R x (fun i => table (e i) (l i)))
    (keys : PT R x (fun i => table (key i) (l i))) (g : PT R x (fun i => key i (v i)))
    (hk : ∀ i, Function.Injective (key i)) (hv : ∀ i, v i ∈ l i) :
    PT R x (fun i => e i (v i)) := by
  classical
  unfold table at keys
  have a := (keys.index g).eq (z := fun i => ticks ((l i).idxOf (v i)))
    (fun i => by rw [idxOf_encode _ (fun _ _ h => hk i h)])
  exact h.nth a (fun i => List.getElem?_idxOf (hv i))

end Generic

namespace Words.Lookup

open CutPaths CutLocal

variable {ι : Type} {R n u B j : ι → ℕ} {x : ι → Tape} {I C : ι → Type}
  {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)}
  {ck : (i : ι) → C i → Tape} {qk : (i : ι) → I i → Tape}
  {c : (i : ι) → C i} {q : (i : ι) → I i}
  {T : (i : ι) → CutPaths.Tables (C i) (I i)}
  {v : (i : ι) → CutLocal.State (C i) (u i) (B i)}

theorem entry (ha : PT R x (fun i => Generate.output (qs i) (cs i)
      (List.range (n i+1)) (T i)))
    (hcs : PT R x (fun i => table (ck i) (cs i))) (hc : PT R x (fun i => ck i (c i)))
    (hck : ∀ i, Function.Injective (ck i)) (hcm : ∀ i, c i ∈ cs i)
    (hj : PT R x (fun i => ticks (j i))) (hj' : ∀ i, j i ≤ n i)
    (hv : PT R x (fun i => ticks (v i (c i)).2.val))
    (hl : ∀ i, (T i (c i) (j i)).length = 2^(B i))
    (hqs : PT R x (fun i => table (qk i) (qs i))) (hq : PT R x (fun i => qk i (q i)))
    (hqk : ∀ i, Function.Injective (qk i)) (hqm : ∀ i, q i ∈ qs i) :
    PT R x (fun i => Tables.row (CutLocal.entry (T i) (j i) (v i) (c i)) (q i)) := by
  unfold Generate.output at ha
  have coord := ha.indirect hcs hc hck hcm
  have cut := coord.nth (v := j) hj (fun i => List.getElem?_range (Nat.lt_succ_of_le (hj' i)))
  unfold Tables.listBits at cut
  have pair := cut.nth (v := fun i => CutLocal.entry (T i) (j i) (v i) (c i)) hv (by
    intro i
    have hi : (v i (c i)).2.val < (T i (c i) (j i)).length := by
      rw [hl i]
      exact (v i (c i)).2.isLt
    dsimp only [CutLocal.entry]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl)
  unfold Tables.vector at pair
  exact pair.indirect hqs hq hqk hqm

end Words.Lookup
end IntervalSums.Machine
