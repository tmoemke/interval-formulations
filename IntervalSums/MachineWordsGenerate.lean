/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsTables
public import IntervalSums.MachineRatPTDyadic
public import IntervalSums.CutConstruct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating every table for the signed counter algorithm

The controller receives the rational prices and scales, and the slot
indices of the endpoints and cuts. It computes the precision and all
multiplicities, levels, caps and thresholds on tape. The output is a
table for each coordinate, then cut, in the supplied orders.
-/
namespace IntervalSums.Machine.Words.Generate
open CutCode CutDyadic Mass

def query {A : Type} (ω scale : A → ℚ) (a b : A → ℕ) (v : A) :=
  Frame.encode (ratField (ω v)) (Frame.encode (ratField (scale v))
    (Frame.encode (field (a v)) (field (b v))))

def coord {A C : Type} (l : List A) (ω : A → ℚ) (scale : C → A → ℚ)
    (a b : A → ℕ) (c : C) := table (query ω (scale c) a b) l

def levels {A : Type} (u : ℕ) (s : A → ℚ) (v : A) := level u (s v)
def caps (e t : ℕ) := 2 ^ min t e

variable {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)]
  {R u d j : ι → Nat} {x : ι → Tape} {l : (i : ι) → List (I i)}
  {g : ι → ℕ → ℕ} {a b : (i : ι) → I i → Nat} {ω s : (i : ι) → I i → ℚ}
  {ε δ : ι → ℚ}

theorem order_sum {A : Type} [Fintype A] {l : List A} (hl : Order l) (f : A → ℚ) :
    (l.map f).sum = ∑ v, f v := by
  classical
  rw [← List.sum_toFinset _ hl.nodup,hl.univ]

theorem sum_pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (ω i) (s i) (a i) (b i)) (l i))) :
    PT R x (fun i => ratField (∑ v, ω i v)) := by
  have z := ha.localInput.left
  unfold query at z
  exact (ha.sumMapRat ω z.left).eq (fun i => by rw [order_sum (hl i)])

theorem level_le (u : ℕ) (s : ℚ) : level u s ≤ height u := by
  rw [level_eq,height_eq]
  exact CutParameters.level_le (CutParameters.height_spec _) _

theorem cap_le (e t : ℕ) : caps e t ≤ 2 ^ e :=
  Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)

theorem cap_bound (m d u : ℕ) (ε δ : ℚ) :
    2 ^ resolution ε ≤ 2 ^ CutConstruct.width m d (height u) (resolution ε) δ := by
  apply Nat.le_trans _ Nat.lt_two_pow_self.le
  unfold CutConstruct.width
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by unfold CutCode.rankBits; positivity))
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem prepare (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (ω i) (s i) (a i) (b i)) (l i)))
    (hu : PT R x (fun i => field (u i))) (he : PT R x (fun i => ratField (ε i)))
    (hb : Bound R (fun i => 2^resolution (ε i))) :
    PT R x (fun i => table (Tables.query (copies (ω i)) (levels (u i) (s i))
      (caps (resolution (ε i))) (a i) (b i)) (l i)) := by
  let idx := fun v : StepIndex l => v.1
  have z := ha.localInput.left
  have p := ha.localInput.right
  unfold query at z
  have hm := ha.size.countNat.eq (z := fun i => field (Fintype.card (I i)))
    (fun i => by rw [(hl i).length])
  have hw := PT.cutCopies (I := fun v => I (idx v)) (ω := fun v => ω (idx v)) (q := record l)
    (p.comp (hm.pull idx)) z.left (p.comp ((sum_pt hl ha).pull idx))
  have ht := (p.comp (hu.pull idx)).cutLevel z.right.left
  have hc := (ht.countNat.minNat (p.comp (he.cutResolution.countNat.pull idx))).ticksNat
    (ht.count_bound.mono (fun _ => Nat.min_le_left _ _))
  have hcap := hc.powTwo.ticksNat ((hb.pull idx).mono (fun _ => cap_le _ _))
  exact ha.tabulate _ (hw.pair (ht.pair
    (z.right.right.left.pair (z.right.right.right.pair hcap))))


def single {A : Type} [Fintype A] (u d : ℕ) (ε δ : ℚ) (ω s : A → ℚ)
    (a b : A → ℕ) (j : ℕ) :=
  CutTables.tables u (height u) (2^resolution ε)
    (precision (2^resolution ε) d δ) (copies ω) (levels u s)
    (caps (resolution ε)) a b j

theorem single_pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (ω i) (s i) (a i) (b i)) (l i)))
    (hu : PT R x (fun i => field (u i))) (hd : PT R x (fun i => field (d i)))
    (he : PT R x (fun i => ratField (ε i))) (hp : PT R x (fun i => ratField (δ i)))
    (hj : PT R x (fun i => field (j i)))
    (hb : Bound R (fun i => 2^(CutConstruct.width (Fintype.card (I i)) (d i)
      (height (u i)) (resolution (ε i)) (δ i)))) :
    PT R x (fun i => Tables.listBits (l i) (single (u i) (d i) (ε i) (δ i)
      (ω i) (s i) (a i) (b i) (j i))) := by
  have bK := hb.mono (g := fun i => 2^resolution (ε i)) (fun _ => cap_bound _ _ _ _ _)
  have hK := he.cutResolution.powTwo
  exact Tables.pt hl (prepare hl ha hu he bK) hu hu.tickDigits (hK.ticksNat bK)
    (hK.cutPrecision hd hp) hj hb (fun _ _ => cap_le _ _) (fun _ _ => level_le _ _)

variable {cuts : ι → List ℕ}

theorem cuts_pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (ω i) (s i) (a i) (b i)) (l i)))
    (hu : PT R x (fun i => field (u i))) (hd : PT R x (fun i => field (d i)))
    (he : PT R x (fun i => ratField (ε i))) (hp : PT R x (fun i => ratField (δ i)))
    (hj : PT R x (fun i => table (fun j => field (g i j)) (cuts i)))
    (hb : Bound R (fun i => 2^(CutConstruct.width (Fintype.card (I i)) (d i)
      (height (u i)) (resolution (ε i)) (δ i)))) :
    PT R x (fun i => table (fun j => Tables.listBits (l i)
      (single (u i) (d i) (ε i) (δ i) (ω i) (s i) (a i) (b i) (g i j))) (cuts i)) := by
  let idx := fun v : StepIndex cuts => v.1
  have z := hj.localInput
  exact hj.tabulate _ (single_pt (fun v => hl (idx v)) (z.right.comp (ha.pull idx))
    (z.right.comp (hu.pull idx)) (z.right.comp (hd.pull idx))
    (z.right.comp (he.pull idx)) (z.right.comp (hp.pull idx)) z.left (hb.pull idx))

variable {C : ι → Type} [∀ i, Fintype (C i)] {cs : (i : ι) → List (C i)}
  {scale : (i : ι) → C i → I i → ℚ} {n : ι → ℕ}

def output {A C : Type} (l : List A) (cs : List C) (cuts : List ℕ)
    (T : C → ℕ → List (CutLists.Pair A)) :=
  table (fun c => table (fun j => Tables.listBits l (T c j)) cuts) cs

/-- The order of cuts can be chosen by the caller. In particular it may
be 'List.range (n+1)' to obtain one table at every cut of the graph.
The input to every subroutine comes from the same raw argument. -/
theorem pt (hl : ∀ i, Order (l i)) (hcs : ∀ i, Order (cs i))
    (ha : PT R x (fun i => table (coord (l i) (ω i) (scale i) (g i ∘ a i) (g i ∘ b i)) (cs i)))
    (hu : PT R x (fun i => field (g i (n i))))
    (he : PT R x (fun i => ratField (ε i))) (hp : PT R x (fun i => ratField (δ i)))
    (hj : PT R x (fun i => table (fun j => field (g i j)) (cuts i)))
    (hb : Bound R (fun i => 2^(CutConstruct.width (Fintype.card (I i)) (Fintype.card (C i))
      (height (g i (n i))) (resolution (ε i)) (δ i)))) :
    PT R x (fun i => output (l i) (cs i) (cuts i)
      (CutConstruct.generate (g i) (n i) (height (g i (n i))) (resolution (ε i))
        (a i) (b i) (fun c => levels (g i (n i)) (scale i c)) (ω i) (δ i))) := by
  let idx := fun v : StepIndex cs => v.1
  have z := ha.localInput
  have hd := ha.size.countNat.eq (z := fun i => field (Fintype.card (C i)))
    (fun i => by rw [(hcs i).length])
  have c := z.left
  unfold coord at c
  have hs := cuts_pt (g := fun v : StepIndex cs => g (idx v))
    (fun v => hl (idx v)) c (z.right.comp (hu.pull idx)) (z.right.comp (hd.pull idx))
    (z.right.comp (he.pull idx)) (z.right.comp (hp.pull idx)) (z.right.comp (hj.pull idx))
    (hb.pull idx)
  unfold output
  exact ha.tabulate _ hs

end IntervalSums.Machine.Words.Generate
