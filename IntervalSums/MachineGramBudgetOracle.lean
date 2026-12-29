/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The polynomial tape evaluator implies the numerical oracle bound

There is one output-width exponent over the entire input family.
Neither the address nor the two rational arguments may change it.
-/

namespace IntervalSums.Machine.GramLP
open Enumerate (Bits)
open Signed.Gram

variable {ι : Type} {R n b : ι → ℕ} {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

theorem bScoreBits (hb : Bound R b) (hi : Bound R n) :
    Bound R (fun i => Enumerate.Data.scoreBits (b i) (n i)) := by
  let c := hb.inc 2
  let cap := ((Bound.const R 4).add (c.inc 1)).add c
  let height := c.add (hi.mul cap)
  let scale := cap.add ((((cap.add c).add c).mul hi).inc 1)
  let m := (Bound.const R 20).add hb
  let h := height.inc 1
  let estimate := ((((m.inc 1).scale 2).inc 1).add h).add
    ((h.add (m.inc 1)).add (m.inc 1))
  exact (estimate.add estimate).add scale

theorem oracle [∀ i, Fintype (I i)] (he : Evaluates p) :
    ∃ v : ℕ, ∀ i, (p i).d.toData.Oracle (p i).L ((p i).L^v) (Fintype.card (I i)) := by
  let L := fun i => (p i).L
  let s := fun i => Enumerate.Data.scoreBits (L i) (Fintype.card (I i))
  have hl := Bound.base L
  have hi := hl.mono (g := fun i => Fintype.card (I i)) (fun i => (p i).size_I)
  have hs : Bound L s := bScoreBits hl hi
  let a := (hs.scale 4).inc 3
  have h := ((((hl.scale 2).inc 1).add (((a.scale 2).inc 1).add a)).inc 2)
  obtain ⟨k,hk⟩ := h
  have hu : PT _ (ScalePT.request (fun i => (p i).code))
      (fun j => ratField ((p j.1).d.score j.2.1 j.2.2.1.val j.2.2.2.val)) := he
  obtain ⟨e,he'⟩ := hu.output
  refine ⟨2*k*e,fun i z x y hx hy hx' hy' => ?_⟩
  let j : ScalePT.Job Z := ⟨i,z,⟨x,hx'⟩,⟨y,hy'⟩⟩
  apply (bits_of_length _).mono
  refine (he' j).trans ?_
  have hL : 2 ≤ L i := Nat.le_add_left _ _
  rw [pow_mul,pow_mul]
  apply Nat.pow_le_pow_left
  refine le_trans ?_ ((hk i).trans (Nat.pow_le_pow_left (by nlinarith) k))
  change (ScalePT.request (fun v => (p v).code) j).length + 2 ≤ 2*L i + 1 +
    (2*(4*s i+3)+1+(4*s i+3))+2
  have hc : ((p i).code z).length ≤ L i := (p i).size_code z
  have h1 : (ratField x).length ≤ 4*s i+3 := bits_length hx
  have h2 : (ratField y).length ≤ 4*s i+3 := bits_length hy
  simp only [ScalePT.request,j,Frame.length_encode]
  omega

end IntervalSums.Machine.GramLP
