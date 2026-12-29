/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairAddressUnary
public import IntervalSums.PairLengths

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deleting both outgoing lists at a terminal computation

A computation can end at a tuple which still has children for other
computations. Its own output at each child consists only of the
verification tag. Its private data too are computed entirely from the
incoming labelled list. The resulting law is an ordinary product law.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Terminal
open Classical Flow Flow.System Layout Draw
noncomputable section

set_option synthInstance.maxSize 2048

variable {m q t l n k r e b : ℕ} {F X I C V M Ω K : Type} {L : Layout n b k r e Ω K}
    (f : Port → F) (read : (I ⊕ C → PairMarked X q l) → Wire F X m q l)

def store : Store (Wire F X m q l) X I C q t l where
  input := read
  output j _ := (f (Wire.side j),none)

def input (ht : t ≤ m) (o : (I ⊕ C) ≃ Fin (slots q t l)) (y : I ⊕ C → PairMarked X q l) :
    Wire F X m q l :=
  if t = 0 then (f .source,none) else Wire.send (f .source) ht (y ∘ o.symm)

/-- Only the source list is supplied to the private readout. -/
def keep (w : V) (pack : (I ⊕ C → PairMarked X q l) → M) (y : I ⊕ C → PairMarked X q l) :
    Ports.Tuple V (Wire F X m q l) M :=
  (w,read y,(f .left,none),(f .right,none),pack y)

theorem erase (w : V) (pack : (I ⊕ C → PairMarked X q l) → M)
    (y : PairRecord X I C q t l) :
    PairInputs.encode (store f read) w (fun z => pack z.source) y = keep f read w pack y.source :=
  rfl

variable (p : PairInputs L X I C q t l) (ω : Ω)

/-- At a terminal list the two labels of each slot use just that
fresh address. No choice from an outgoing list survives. -/
theorem fresh [IsEmpty I] (z : Draw X I C q t l) :
    (p.truth ω z).source = Sum.elim (fun i => isEmptyElim i) (p.code ω ∘ z.fresh) := by
  unfold PairInputs.truth
  rw [pair_input]
  funext i
  cases i with
  | inl i => exact isEmptyElim i
  | inr j => rfl

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (μ : Law Bool) (v : Bool → Law X) (hv : ∀ j, (v j).Normal)

include hv in
theorem deletion [Fintype X] [∀ j, Nonempty (I ↪ Child q t l j)]
    (w : V) (pack : (I ⊕ C → PairMarked X q l) → M)
    (g : Ports.Tuple V (Wire F X m q l) M → ℝ) :
    (Draw.experiment μ v q t l).avg (fun z =>
      g (PairInputs.encode (store f read) w (fun y => pack y.source) (p.truth ω z))) =
      (((μ.bind v).map (p.code ω)).iid (I ⊕ C)).avg (fun y => g (keep f read w pack y)) :=
  pair_parent_law p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂ p.u μ v hv
    (fun y => g (keep f read w pack y))

include hv in
theorem outgoing (t : ℕ) (code : X → PairMarked X q l) (i : Port) (hi : i ≠ .source)
    (g : Wire F X m q l → ℝ) :
    ((store f read (t := t)).report μ v code i).avg g = g (f i,none) := by
  have hn (j : Bool) : (((v j).map code).iid (Child q t l j)).Normal :=
    Law.iid_normal _ (show ((v j).map code).Normal from hv j)
  cases i with
  | source => exact (hi rfl).elim
  | left | right =>
    simp only [Store.report,store,Law.map_avg,Law.avg_const _ (hn _)]
    rfl

/-- At the final scheduled depth all children have zero slots. -/
theorem last_empty (d l : ℕ) (j : Bool) : IsEmpty (Child (2^d) d l j) := by
  unfold Child
  rw [Lengths.last]
  infer_instance

theorem last_fresh (d l : ℕ) : IsEmpty (Lengths.Chosen (2^d) d l) := by
  letI := last_empty d l false
  exact ⟨fun i => isEmptyElim (Lengths.into (2^d) d l false i)⟩

abbrev LastInputs (L : Layout n b k r e Ω K) (X : Type) (d l : ℕ) :=
  PairInputs L X (Lengths.Chosen (2^d) d l) (Lengths.Fresh (2^d) d l) (2^d) d l

abbrev EarlyInputs (L : Layout n b k r e Ω K) (X : Type) (q t l : ℕ) :=
  PairInputs L X Empty (Fin (slots q t l)) q t l

def last {d : ℕ} (a : LastInputs L X d l) : LastInputs L X d l :=
  { a with u := Lengths.order (2^d) d l }

def early (a : EarlyInputs L X q t l) : EarlyInputs L X q t l :=
  { a with u := Equiv.emptySum _ _ }

end
end IntervalSums.Upper.NamedKey.GridFit.Terminal
