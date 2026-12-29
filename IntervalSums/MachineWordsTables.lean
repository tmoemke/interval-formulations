/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsMass
public import IntervalSums.MachineRatPTDigits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both counter vectors at a cut

One pass computes the start fields in each orientation. Each generated
candidate is decoded for every query, with its own level and cap, using
the same two oriented lists. The output follows the exact order of
'CutTables.tables'. The argument covers all cuts, including both ends.
-/
namespace IntervalSums.Machine.Words.Tables
open CutCode CutTables Mass Dimensions

def query {A : Type} (w lev : A → ℕ) (cap : ℕ → ℕ) (a b : A → ℕ) (v : A) :=
  Frame.encode (field (w v)) (Frame.encode (ticks (lev v))
    (Frame.encode (field (a v)) (Frame.encode (field (b v)) (ticks (cap (lev v))))))

def row {A : Type} (p : CutLists.Pair A) (v : A) := Frame.encode (ticks (p.1 v)) (ticks (p.2 v))

def vector {A : Type} (l : List A) (p : CutLists.Pair A) := table (row p) l

def pair {A : Type} [Fintype A] (n h K k : ℕ) (w lev : A → ℕ) (cap : ℕ → ℕ)
    (a b : A → ℕ) (j : ℕ) (rs : List (List Row)) : CutLists.Pair A :=
  (decode h k w lev (fun i => a i + 1) cap j 0 rs,
    decode h k w lev (fun i => n - b i + 1) cap (n-j) K rs)

variable {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)]
  {R n h K k j : ι → Nat} {x : ι → Tape} {l : (i : ι) → List (I i)}
  {w lev a b : (i : ι) → I i → Nat} {cap : ι → Nat → Nat}
  {rs : ι → List (List Row)}

omit [∀ i, Fintype (I i)] in
theorem left_pt
    (ha : PT R x (fun i => table (query (w i) (lev i) (cap i) (a i) (b i)) (l i))) :
    PT R x (fun i => table (entry (w i) (lev i) (fun v => a i v + 1)) (l i)) := by
  have z := ha.localInput.left
  unfold query at z
  exact ha.tabulate _ (z.left.pair (z.right.left.pair
    (z.right.right.left.addNat (b := fun _ => 1) (PT.const z.input _))))

omit [∀ i, Fintype (I i)] in
theorem right_pt
    (ha : PT R x (fun i => table (query (w i) (lev i) (cap i) (a i) (b i)) (l i)))
    (hn : PT R x (fun i => field (n i))) :
    PT R x (fun i => table (entry (w i) (lev i) (fun v => n i - b i v + 1)) (l i)) := by
  have z := ha.localInput.left
  have d := ha.localInput.right.comp (hn.pull (fun s : StepIndex l => s.1))
  unfold query at z
  exact ha.tabulate _ (z.left.pair (z.right.left.pair
    ((d.subNat z.right.right.right.left).addNat (b := fun _ => 1) (PT.const z.input _))))

theorem pair_pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (w i) (lev i) (cap i) (a i) (b i)) (l i)))
    (hn : PT R x (fun i => field (n i))) (hh : PT R x (fun i => ticks (h i)))
    (hK : PT R x (fun i => ticks (K i))) (hk : PT R x (fun i => field (k i)))
    (hj : PT R x (fun i => field (j i)))
    (hr : PT R x (fun i => Rows.bits (widthOf (k i)) (rs i)))
    (hv : ∀ i, Access.Valid (widthOf (k i)) (h i+1) (2*K i) (rs i))
    (hc : ∀ i v, cap i (lev i v) ≤ K i) (ht : ∀ i v, lev i v ≤ h i) :
    PT R x (fun i => vector (l i) (pair (n i) (h i) (K i) (k i)
      (w i) (lev i) (cap i) (a i) (b i) (j i) (rs i))) := by
  let idx := fun s : StepIndex l => s.1
  let q := record l
  have z := ha.localInput.left
  have u := ha.localInput.right
  unfold query at z
  have good (s : StepIndex l) : Access.Valid (widthOf (k s.1)) (h s.1+1)
      (rs s.1).length (rs s.1) := by
    rw [(hv s.1).ranks]
    exact hv _
  have g : ∀ s : StepIndex l, K s.1 + cap s.1 (lev s.1 (q s)) ≤ (rs s.1).length := by
    intro s
    rw [(hv s.1).ranks,Nat.two_mul]
    exact Nat.add_le_add_left (hc _ _) _
  have one : PT _ _ (fun _ => field 1) := PT.const z.input _
  have left := decode_pt (q := q) (cap := fun s : StepIndex l => cap s.1)
    (fun s => hl s.1) (u.comp ((left_pt ha).pull idx))
    (u.comp (hk.pull idx)) (u.comp (hh.pull idx)) z.right.left (u.comp (hj.pull idx))
    (z.right.right.left.addNat one) (skip := fun _ => 0) (PT.const u.input _)
    z.right.right.right.right (u.comp (hr.pull idx)) good
    (fun s => Nat.le_trans (Nat.add_le_add_right (Nat.zero_le _) _) (g s)) (fun s => ht _ _)
  have right := decode_pt (q := q) (cap := fun s : StepIndex l => cap s.1)
    (fun s => hl s.1) (u.comp ((right_pt ha hn).pull idx))
    (u.comp (hk.pull idx)) (u.comp (hh.pull idx)) z.right.left (u.comp ((hn.subNat hj).pull idx))
    (((u.comp (hn.pull idx)).subNat z.right.right.right.left).addNat one) (u.comp (hK.pull idx))
    z.right.right.right.right (u.comp (hr.pull idx)) good g (fun s => ht _ _)
  exact ha.tabulate (fun i => row (pair (n i) (h i) (K i) (k i)
    (w i) (lev i) (cap i) (a i) (b i) (j i) (rs i))) (left.pair right)


def listBits {A : Type} (l : List A) (ts : List (CutLists.Pair A)) := table (vector l) ts

theorem pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (w i) (lev i) (cap i) (a i) (b i)) (l i)))
    (hn : PT R x (fun i => field (n i))) (hh : PT R x (fun i => ticks (h i)))
    (hK : PT R x (fun i => ticks (K i))) (hk : PT R x (fun i => field (k i)))
    (hj : PT R x (fun i => field (j i)))
    (hp : Bound R (fun i => 2^(2*K i * CutCode.rankBits (k i) (Fintype.card (I i)) (h i))))
    (hc : ∀ i v, cap i (lev i v) ≤ K i) (ht : ∀ i v, lev i v ≤ h i) :
    PT R x (fun i => listBits (l i) (tables (n i) (h i) (K i) (k i)
      (w i) (lev i) (cap i) (a i) (b i) (j i))) := by
  let c := fun i => candidates (k i) (Fintype.card (I i)) (h i) (K i)
  let idx := fun s : StepIndex c => s.1
  let p := fun i => pair (n i) (h i) (K i) (k i) (w i) (lev i) (cap i) (a i) (b i) (j i)
  have hm := ha.size.countNat.eq (z := fun i => field (Fintype.card (I i)))
    (fun i => by rw [(hl i).length])
  have words := Dimensions.generate hk hm hh hK hp
  have z := words.localInput
  have rowBody := pair_pt (fun s : StepIndex c => hl s.1) (z.right.comp (ha.pull idx))
    (z.right.comp (hn.pull idx)) (z.right.comp (hh.pull idx)) (z.right.comp (hK.pull idx))
    (z.right.comp (hk.pull idx)) (z.right.comp (hj.pull idx)) z.left
    (fun s => Access.candidate_valid (record_mem c s)) (fun s => hc s.1) (fun s => ht s.1)
  apply (words.tabulate (fun i bs => vector (l i) (p i bs)) rowBody).eq
  intro i
  rw [listBits,tables,table,table,List.map_map]
  rfl

end IntervalSums.Machine.Words.Tables
