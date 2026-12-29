/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRightFold
public import IntervalSums.MachineWordsLists
public import IntervalSums.MachinePathEdges
public import IntervalSums.EnumerateProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Products of explicitly enumerated, input-dependent types
-/
namespace IntervalSums.Machine
variable {ι : Type} {R n : ι → Nat} {x : ι → Tape}
    {A B : ι → Type} {e : (i : ι) → A i → Tape} {f : (i : ι) → B i → Tape}
    {a : (i : ι) → List (A i)} {b : (i : ι) → List (B i)}

theorem PT.bindRows (h : PT R x (fun i => table (e i) (a i))) (g : (i : ι) → A i → List (B i))
    (body : PT (fun j : StepIndex a => R j.1)
      (fun j => Frame.encode (e j.1 (record a j)) (x j.1))
      (fun j => table (f j.1) (g j.1 (record a j)))) :
    PT R x (fun i => table (f i) ((a i).flatMap (g i))) :=
  (h.collect (fun i v => table (f i) (g i v)) body).eq (fun _ => (table_flatMap _ _ _).symm)

theorem PT.mapRows (h : PT R x (fun i => table (e i) (a i))) (g : (i : ι) → A i → B i)
    (body : PT (fun j : StepIndex a => R j.1)
      (fun j => Frame.encode (e j.1 (record a j)) (x j.1))
      (fun j => f j.1 (g j.1 (record a j)))) :
    PT R x (fun i => table (f i) ((a i).map (g i))) :=
  (h.tabulate (fun i v => f i (g i v)) body).eq
    (fun i => by simp only [table,List.map_map,Function.comp_def])

theorem PT.depProduct (h : PT R x (fun i => table (e i) (a i)))
    (g : PT R x (fun i => table (f i) (b i))) :
    PT R x (fun i => table (pairKey (e i) (f i)) ((a i).product (b i))) := by
  have ha := h.localInput
  have hb := ha.right.comp (g.pull (fun j : StepIndex a => j.1))
  have hz := hb.localInput
  have hu := hz.right.left.pair hz.left
  have hv := hb.mapRows (B := fun j : StepIndex a => A j.1 × B j.1) (f := fun j : StepIndex a => pairKey (e j.1) (f j.1)) (fun (j : StepIndex a) v => (record a j,v)) hu
  exact h.bindRows (fun i u => (b i).map (fun v => (u,v))) hv

namespace Catalog
def opt {A : Type} (e : A → Tape) : Option A → Tape
  | none => [false]
  | some a => true :: e a

def vec {n : Nat} {A : Fin n → Type} (e : ∀ i, A i → Tape) (v : ∀ i, A i) :=
  table (fun i => e i (v i)) (List.finRange n)

def fin {n : Nat} (a : Fin n) := ticks a.val

theorem opt_inj {A : Type} {e : A → Tape} (h : Function.Injective e) :
    Function.Injective (opt e) := by
  rintro (_|a) (_|b) he <;> simp [opt,h.eq_iff] at *
  assumption

theorem pair_inj {A B : Type} {e : A → Tape} {f : B → Tape}
    (h : Function.Injective e) (g : Function.Injective f) : Function.Injective (pairKey e f) := by
  intro p q he
  obtain ⟨hl,hr⟩ := Words.Lists.Input.frame_inj he
  exact Prod.ext (h hl) (g hr)

theorem fin_inj {n : Nat} : Function.Injective (fin (n := n)) := by
  intro p q he
  apply Fin.ext
  simpa [fin,ticks] using congrArg List.length he

theorem vec_inj {n : Nat} {A : Fin n → Type} {e : ∀ i, A i → Tape}
    (h : ∀ i, Function.Injective (e i)) : Function.Injective (vec e) := by
  intro p q he
  have hv := Words.Lists.Input.rows_injective he
  funext i
  apply h i
  have hi := congrArg (fun l : List Tape => l[i.val]?) hv
  simp only [List.getElem?_map,List.getElem?_eq_getElem
    (show i.val < (List.finRange n).length by simp),Option.map_some,Option.some.injEq] at hi
  rw [List.getElem_finRange] at hi
  exact hi

theorem vec_cons {n : Nat} {A : Fin (n+1) → Type} (e : ∀ i, A i → Tape)
    (v : A 0) (w : ∀ i : Fin n, A i.succ) :
    vec e (Fin.cons v w) = Frame.encode (e 0 v) (vec (fun i => e i.succ) w) := by
  simp only [vec,List.finRange_succ,table_cons,Fin.cons_zero]
  simp [table,Function.comp_def]
end Catalog

theorem PT.optionRows (h : PT R x (fun i => table (e i) (a i))) :
    PT R x (fun i => table (Catalog.opt (e i)) (none :: (a i).map some)) := by
  have z := h.localInput
  have t := h.mapRows (f := fun i => Catalog.opt (e i)) (fun _ => some)
    ((PT.const z.input [true]).append z.left)
  exact (PT.const h.input [false]).pair t

theorem PT.finRows (h : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => table Catalog.fin (List.finRange (n i))) :=
  Path.Counter.range_fin_pt ticks (Words.Lists.range_pt h)

theorem PT.filterMapRows (h : PT R x (fun i => table (e i) (a i)))
    (g : (i : ι) → A i → Option (B i))
    (body : PT (fun j : StepIndex a => R j.1)
      (fun j => Frame.encode (e j.1 (record a j)) (x j.1))
      (fun j => table (f j.1) (g j.1 (record a j)).toList)) :
    PT R x (fun i => table (f i) ((a i).filterMap (g i))) := by
  refine (h.bindRows (f := f) (fun i v => (g i v).toList) body).eq ?_
  intro i
  congr 1
  induction a i with
  | nil => rfl
  | cons v l ih => cases hh : g i v <;> simp [hh,ih]

end IntervalSums.Machine
