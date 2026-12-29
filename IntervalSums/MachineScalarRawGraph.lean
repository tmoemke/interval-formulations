/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalarRawPT
public import IntervalSums.MachineOrdData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar transition tests and letter tables

The ordinary grammar takes integer contributions. The original signed
linear objective still uses the supplied rationals. A single scan of
the original position rows can produce either table.
-/

namespace IntervalSums.Machine.ScalarRaw

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {s t : (i : ι) → S i} {a : (i : ι) → A i} {j : (i : ι) → Fin (n i)}

theorem ordEnds (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => OrdPT.ends (p i).P (p i).sk (p i).ss) := ends h

theorem ordTransitions (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => OrdPT.transitions (p i).P (p i).sk (p i).ak (p i).ss (p i).aa) :=
  transitions h

theorem initial (h : PT R x (fun i => (p i).input))
    (hs : PT R x (fun i => (p i).sk (s i))) :
    TestsPT R x (fun i => (p i).P.initial (s i)) := by
  have v := ends h
  unfold Request.ends at v
  exact v.left.ordAt hs (fun i => (p i).sk_inj)

theorem final (h : PT R x (fun i => (p i).input))
    (hs : PT R x (fun i => (p i).sk (s i))) :
    TestsPT R x (fun i => (p i).P.final (s i)) := by
  have v := ends h
  unfold Request.ends at v
  exact v.right.ordAt hs (fun i => (p i).sk_inj)

theorem transition (h : PT R x (fun i => (p i).input))
    (hj : PT R x (fun i => ticks (j i).val)) (hs : PT R x (fun i => (p i).sk (s i)))
    (ha : PT R x (fun i => (p i).ak (a i))) (ht : PT R x (fun i => (p i).sk (t i))) :
    TestsPT R x (fun i => (p i).P.transition (j i) (s i) (a i) (t i)) :=
  (ordTransitions h).ordTransition (fun i => (p i).sk_inj) (fun i => (p i).ak_inj) hj ha hs ht

theorem amount (h : PT R x (fun i => (p i).input))
    (hj : PT R x (fun i => ticks (j i).val)) (ha : PT R x (fun i => (p i).ak (a i))) :
    PT R x (fun i => Frame.encode (ratField ((p i).d.contribution (j i) (a i)))
      (ratField ((p i).c (j i) (a i)))) := by
  have v := amounts h
  unfold Request.amounts at v
  exact (v.ordPos hj).ordAt ha (fun i => (p i).ak_inj)

theorem unit (h : PT R x (fun i => (p i).input))
    (hj : PT R x (fun i => ticks (j i).val)) (ha : PT R x (fun i => (p i).ak (a i))) :
    PT R x (fun i => field ((p i).units (j i) (a i))) :=
  (scales h).scaleUnit (amount h hj ha).left

theorem cost (h : PT R x (fun i => (p i).input))
    (hj : PT R x (fun i => ticks (j i).val)) (ha : PT R x (fun i => (p i).ak (a i))) :
    PT R x (fun i => ratField ((p i).c (j i) (a i))) :=
  (amount h hj ha).right


theorem increments (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => OrdPT.increments (p i).units (p i).ak (p i).aa) := by
  let idx := fun j : StepIndex (fun i => List.finRange (n i)) => j.1
  let sub := fun k : StepIndex (fun j => (p (idx j)).aa.data) => k.1
  have v := amounts h
  unfold Request.amounts assoc at v
  have g := v.localInput
  have cache := g.right.comp ((scales h).pull idx)
  have z := g.left.localInput
  have u := (z.right.comp (cache.pull sub)).scaleUnit z.left.right.left
  exact v.tabulate _ (g.left.tabulate _ (z.left.left.pair u))

def Request.costs {S A I Z : Type} {n : Nat} (p : Request S A I Z n) :=
  table (fun j => assoc p.ak (fun a => ratField (p.c j a)) p.aa.data) (List.finRange n)

theorem costs (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).costs) := by
  have v := amounts h
  unfold Request.amounts assoc at v
  have g := v.localInput.left
  have z := g.localInput.left
  exact v.tabulate _ (g.tabulate _ (z.left.pair z.right.right))

end IntervalSums.Machine.ScalarRaw
