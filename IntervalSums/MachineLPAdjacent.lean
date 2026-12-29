/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The finite control for adjacent-block observations -/
namespace IntervalSums.Machine.Gate
open Single
open RankData.Adjacent

def flag (b : Bool) : Tape := [b]
def adjacent (u : State) : Tape := pairKey flag (Catalog.opt flag) u

theorem flag_inj : Function.Injective flag :=
  fun _ _ h => (List.cons.inj h).1

theorem adjacent_inj : Function.Injective adjacent :=
  Catalog.pair_inj flag_inj (Catalog.opt_inj flag_inj)

variable {ι : Type} {R l u s t : ι → ℕ} {x : ι → Tape}
    {a b : ι → State} {missing right : ι → Bool} {p : ι → ℕ → ℕ → Bool}

theorem vacancy (h : PT R x (fun i => [missing i])) :
    PT R x (fun i => adjacent (vacant (missing i))) :=
  PT.fixedMap (a := missing) (e := flag) h flag_inj (fun b => adjacent (vacant b))

theorem start (h : PT R x (fun i => [missing i])) (hp : Range R x p)
    (hl : PT R x (fun i => ticks (l i))) (hu : PT R x (fun i => ticks (u i))) :
    PT R x (fun i => adjacent (base (missing i) (p i) (l i) (u i))) := by
  have v := hl.countNat.ltNat hu.countNat
  have z := v.ite (hp.eval hl hu) h
  exact (z.pair (PT.const h.input [false])).eq (fun i => by
    by_cases h : l i < u i <;> simp only [base,decide_eq_true_eq,h,if_true,if_false] <;> rfl)

theorem combine (hr : PT R x (fun i => [right i])) (ht : PT R x (fun i => ticks (t i)))
    (hs : PT R x (fun i => ticks (s i))) (ha : PT R x (fun i => adjacent (a i)))
    (hb : PT R x (fun i => adjacent (b i))) :
    PT R x (fun i => adjacent (merge (right i) (t i) (s i) (a i) (b i))) := by
  let code := pairKey flag (pairKey flag (pairKey adjacent adjacent))
  have inj : Function.Injective code := Catalog.pair_inj flag_inj
    (Catalog.pair_inj flag_inj (Catalog.pair_inj adjacent_inj adjacent_inj))
  let v := fun i => (right i,decide (t i < s i),a i,b i)
  have g : PT R x (fun i => code (v i)) :=
    hr.pair ((ht.countNat.ltNat hs.countNat).pair (ha.pair hb))
  exact (g.fixedMap inj (fun z => adjacent (merge z.1 0 z.2.1.toNat z.2.2.1 z.2.2.2))).eq
    (fun i => by by_cases h : t i < s i <;> simp [v,merge,h])

theorem last (h : PT R x (fun i => [missing i])) (ha : PT R x (fun i => adjacent (a i))) :
    PT R x (fun i => [(a i).2.getD (missing i)]) :=
  PT.fixedMap (a := fun i => (a i,missing i)) (e := pairKey adjacent flag)
    (ha.pair h) (Catalog.pair_inj adjacent_inj flag_inj) (fun z => [z.1.2.getD z.2])

theorem indicator (ha : PT R x (fun i => adjacent (a i)))
    (hb : PT R x (fun i => adjacent (b i))) :
    PT R x (fun i => ratField (if a i = b i then 1 else 0)) := by
  apply PT.testRat
  apply (ha.same hb).eq
  intro i
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp [adjacent_inj.eq_iff]

end IntervalSums.Machine.Gate
