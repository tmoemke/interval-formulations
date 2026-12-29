/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsBook
public import IntervalSums.MachineDyadicScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed rewards on expanded transitions

A prepared book of tables can be shared by all layers. Each reward
uses the original coefficient at the current layer and arc together
with one score description per address for that base arc. The machine
forms the complete signed reward, including all endpoint penalties.
-/
namespace IntervalSums.Machine.Words.Reward
open CutGraph CutLocal Mass Dyadic

variable {ι : Type} {R n N B : ι → ℕ} {x : ι → Tape}
    {I C D G : ι → Type} {Z : (i : ι) → Rational.Input (G i) (C i) (I i) (D i) (n i)}
    {T : (i : ι) → CutPaths.Tables (C i) (I i)}
    {e : (i : ι) → Edge (G i) (C i) (N i) (B i)}
    {j : (i : ι) → Fin (n i+1)}
    {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)} {ds : (i : ι) → List (D i)}
    {ck : (i : ι) → C i → Tape} {key : (i : ι) → I i → Tape}
    {code : (i : ι) → D i → G i → Tape} {name : (i : ι) → G i → Tape}

theorem reindex {κ : Type} (he : Evaluates Z code cs) (f : κ → ι) :
    Evaluates (fun v => Z (f v)) (fun v => code (f v)) (fun v => cs (f v)) := by
  let idx := fun v : Job (fun i => D (f i)) (fun i => G (f i)) (fun i => C (f i)) =>
    (⟨f v.1,v.2⟩ : Job D G C)
  unfold Evaluates at he
  exact he.pull idx

variable [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]

theorem pt
    (he : Evaluates Z code cs) (hd : ∀ i, Order (ds i))
    (hc : ∀ i, Order (cs i)) (hq : ∀ i, Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i).val))
    (hbook : PT R x (fun i => Book.data (Z i) (ck i) (key i) (cs i) (qs i) (T i)))
    (hedge : PT R x (fun i => Path.Counter.edgeName (name i) (cs i) (e i)))
    (horig : PT R x (fun i => ratField ((Z i).orig (j i) (e i).1)))
    (hprice : PT R x (fun i => table
      (priceInput (code i) (e i).1 (key i) (Z i).query (Z i).cut (Z i).w) (ds i))) :
    PT R x (fun i => ratField (Rational.reward (Z i) (T i) (j i) (e i))) := by
  unfold Book.data at hbook
  unfold Path.Counter.edgeName at hedge
  have hcname := hbook.left
  have hqname := hbook.right.left
  have hr := hbook.right.right.left
  have hp := hbook.right.right.right.left
  have ht := hbook.right.right.right.right
  have hs := hedge.right
  have hj' := fun i => Nat.le_of_lt_succ (j i).isLt
  have hscore := Dyadic.scores he hd hc hq hck hk hl hj hj' hr hcname hqname hs.right
    hp ht hprice
  have haddr := Dyadic.priceAddress (Z := Z) hprice
  have hpen := Penalty.sum_pt (Z := Z) hc hq hck hk hl hj hj' hr hcname hqname hs.left hs.right
    hp ht hd haddr
  exact (horig.addRat hscore).subRat hpen


def prices {G C I D : Type} {n : ℕ} (Z : Rational.Input G C I D n)
    (key : I → Tape) (name : G → Tape) (code : D → G → Tape)
    (ds : List D) (gs : List G) :=
  assoc name (fun g => table (priceInput code g key Z.query Z.cut Z.w) ds) gs

def originals {G : Type} {n : ℕ} (orig : Fin (n+1) → G → ℚ)
    (name : G → Tape) (gs : List G) :=
  table (fun j => assoc name (fun g => ratField (orig j g)) gs) (List.finRange (n+1))

variable {gs : (i : ι) → List (G i)}

theorem from_tables
    (he : Evaluates Z code cs) (hd : ∀ i, Order (ds i))
    (hc : ∀ i, Order (cs i)) (hq : ∀ i, Order (qs i))
    (hck : ∀ i, Function.Injective (ck i)) (hk : ∀ i, Function.Injective (key i))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i).val))
    (hbook : PT R x (fun i => Book.data (Z i) (ck i) (key i) (cs i) (qs i) (T i)))
    (hedge : PT R x (fun i => Path.Counter.edgeName (name i) (cs i) (e i)))
    (hg : ∀ i, Order (gs i)) (hname : ∀ i, Function.Injective (name i))
    (horig : PT R x (fun i => originals (Z i).orig (name i) (gs i)))
    (hprice : PT R x (fun i => prices (Z i) (key i) (name i) (code i) (ds i) (gs i))) :
    PT R x (fun i => ratField (Rational.reward (Z i) (T i) (j i) (e i))) := by
  have nm := hedge
  unfold Path.Counter.edgeName at nm
  unfold originals at horig
  unfold prices at hprice
  have cost := horig.nth (v := j) hj (fun i => by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (j i).isLt),
      List.getElem_finRange]
    rfl)
  have f := fun i a h => @hname i a (e i).1 h
  have g := fun i => (hg i).nodup
  have l := fun i => (hg i).complete (e i).1
  exact pt he hd hc hq hck hk hl hj hbook hedge
    (cost.lookup nm.left f g l) (hprice.lookup nm.left f g l)

end IntervalSums.Machine.Words.Reward
