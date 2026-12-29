/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPLeaves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Values on a marked subset of an ordered alphabet -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot.Band Anchor.Subdivision
open Catalog Single ReaderData Words.Dimensions Slice.Rational
open Enumerate (Input)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R n a D d f t : ι → ℕ} {x : ι → Machine.Tape}

def masked {n : ℕ} {A : Type} (e : A → Machine.Tape) (K : Finset (Fin n)) (v : K → A) :=
  vec (fun _ => opt e) (fun j => if h : j ∈ K then some (v ⟨j,h⟩) else none)

theorem masked_inj {n : ℕ} {A : Type} {e : A → Machine.Tape}
    (he : Function.Injective e) (K : Finset (Fin n)) :
    Function.Injective (masked e K) := by
  intro u v h
  have eq := vec_inj (fun _ => opt_inj he) h
  funext j
  simpa [j.property] using congrFun eq j.val

variable {K : (i : ι) → Finset (Fin (n i))} {A : ι → Type}
    {e : (i : ι) → A i → Machine.Tape} {v : (i : ι) → K i → A i}
    {l : (i : ι) → Input (A i)}

theorem masked_pt (hn : PT R x (fun i => ticks (n i)))
    (hk : PT R x (fun i => mask (K i)))
    (hv : PT R x (fun i => Factor.key (indices (K i)) (fun _ => e i) (v i))) :
    PT R x (fun i => masked (e i) (K i) (v i)) := by
  unfold Factor.key at hv
  have g := (indices_pt hn hk).zipTables hv
  unfold masked
  apply hn.writeVec
  intro κ ix j y hy hj
  let valid := fun z => j z ∈ K (ix z)
  have hc := mem_pt (hy.comp (hk.pull ix)) hj
  apply hc.split
  · have eq (z : {i // ScalePT.bit (valid i) = false}) : ¬ j z ∈ K (ix z) :=
      (ScalePT.bit_false _).mp z.property
    simp only [eq,dif_neg,not_false_eq_true,opt]
    exact PT.const (hy.input.pull Subtype.val) _
  · let r := fun z : {i // ScalePT.bit (valid i) = true} => z.val
    have eq (z : {i // ScalePT.bit (valid i) = true}) : j (r z) ∈ K (ix (r z)) :=
      (ScalePT.bit_true _).mp z.property
    let u := fun z => (⟨j (r z),eq z⟩ : ↥(K (ix (r z))))
    have h := (hy.comp (g.pull ix)).pull r
    have f := PT.ordAt (ys := fun z => indices (K (ix (r z)))) (t := u)
      (name := fun _ q => fin q.val) (values := fun z q => e (ix (r z)) (v (ix (r z)) q))
      h (hj.pull r) (fun _ _ _ a => Subtype.ext (fin_inj a))
    exact ((PT.const f.input [true]).append f).eq (fun z => by
      change _ = opt _ (if h : j (r z) ∈ K (ix (r z)) then some (v (ix (r z)) ⟨j (r z),h⟩) else none)
      rw [dif_pos (eq z)]
      rfl)

def assigned {n : ℕ} {A : Type} (K : Finset (Fin n)) (l : Input A) : Input (K → A) :=
  Factor.order (indices K) (fun _ => l)

theorem assigned_pt [∀ i, Fintype (A i)] (hn : PT R x (fun i => ticks (n i)))
    (hk : PT R x (fun i => mask (K i))) (hp : ∀ i, (K i).card ≤ 2)
    (hl : PT R x (fun i => table (e i) (l i).data)) :
    PT R x (fun i => table (masked (e i) (K i)) (assigned (K i) (l i)).data) := by
  have hb : Bound R (fun i => Fintype.card (A i)) := by
    have h := hl
    unfold table at h
    exact h.length.count_bound.mono (by intro i; rw [List.length_map,GramDot.length_order])
  have count : Bound R (fun i => Fintype.card (K i → A i)) := by
    apply ((hb.inc 1).pow 2).mono
    intro i
    rw [Fintype.card_fun,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (hp i))
  have g := indices_pt hn hk
  let ix := fun j : StepIndex (fun i => (indices (K i)).data) => j.1
  have h := g.tabulate (fun i _ => table (e i) (l i).data) (g.localInput.right.comp (hl.pull ix))
  have r := PT.functionRows (l := fun i => indices (K i)) (Q := fun i _ => A i)
    (q := fun i _ => l i) (g := fun i _ => e i) h count
  let u := fun j : StepIndex (fun i => (assigned (K i) (l i)).data) => j.1
  exact r.tabulate (fun i => masked (e i) (K i))
    (masked_pt (r.localInput.right.comp (hn.pull u)) (r.localInput.right.comp (hk.pull u)) r.localInput.left)

end
end IntervalSums.Machine.Physical
