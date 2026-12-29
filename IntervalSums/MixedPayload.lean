/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedCodes
public import IntervalSums.ServiceDPMarks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Exact and rational payloads of each original production
The LP printer writes the charge, an optional reward coordinate and
the names of the unit coordinates. The optimizer uses the same names
along with the signed local score.
-/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord
noncomputable section

variable (C : Case)

def name : Exact C.G C.I C.n → Tape
  | .inl (.inl (j,e)) => Frame.encode [false] (Frame.encode [false]
      (Frame.encode (field j.val) (C.data.arc e)))
  | .inl (.inr j) => Frame.encode [false] (Frame.encode [true] (field j.val))
  | .inr i => Frame.encode [true] (C.data.name i)

theorem name_inj : Function.Injective C.name := by
  rintro ((⟨j,e⟩|j)|i) ((⟨k,f⟩|k)|u) h <;> simp only [name] at h
  · obtain ⟨a,b⟩ := frame_pair (frame_pair (frame_pair h).2).2
    exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext (Fin.ext (Codec.nat.injective a)) (C.data.ai b)))
  · exact absurd (frame_pair (frame_pair h).2).1 (by decide)
  · exact absurd (frame_pair h).1 (by decide)
  · exact absurd (frame_pair (frame_pair h).2).1 (by decide)
  · exact congrArg Sum.inl (congrArg Sum.inr
      (Fin.ext (Codec.nat.injective (frame_pair (frame_pair h).2).2)))
  · exact absurd (frame_pair h).1 (by decide)
  · exact absurd (frame_pair h).1 (by decide)
  · exact absurd (frame_pair h).1 (by decide)
  · exact congrArg Sum.inr (C.data.ni (frame_pair h).2)

def due : Act C.X C.B → ℚ
  | .inl (p,e) => if p.block = initial C.n then C.data.charge e else 0
  | .inr (.inl _) => 0
  | .inr (.inr p) => C.data.charge p.edge

def donation : Act C.X C.B → Option (C.I × ℚ)
  | .inr (.inl ⟨p,k,y⟩) =>
    if y then some (p.offers.get k,C.data.report (p.offers.get k) p.edge) else none
  | _ => none

def penalty (t : Act C.X C.B) :=
  (match C.donation t with
   | some (i,r) => C.data.weight i * r
   | none => 0) - C.due t

def component (i : C.I) : Option (C.I × ℚ) → ℚ
  | none => 0
  | some (j,r) => if j = i then r else 0

def pair (a : C.I × ℚ) := Frame.encode (C.data.name a.1) (ratField a.2)

def payload (solve : Bool) (t : Act C.X C.B) : Tape :=
  let keys := table C.name (ServiceDP.outputs t)
  if solve then
    Frame.encode (field (height (src t))) (Frame.encode (ratField (C.penalty t)) keys)
  else
    Frame.encode (ratField (C.due t)) (Frame.encode (table C.pair (C.donation t).toList) keys)

theorem due_eq (t : Act C.X C.B) :
    (C.due t : ℝ) = fees (C.X.readPrice C.ε C.T C.μ) (parts t) := by
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · simp only [parts,due]; split <;> simp [fees,C.data.hc]
  · simp [due,parts,fees]
  · simp only [parts,due,branch]; split <;> split <;> simp [fees,C.data.hc]

theorem component_eq (t : Act C.X C.B) (i : C.I) :
    (C.component i (C.donation t) : ℝ) = estimate C.ε C.T i t := by
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · simp [component,donation,estimate,ticket]
  · cases y
    · simp [component,donation,estimate,ticket]
    · simp only [component,donation,estimate,ticket,and_true,if_true]
      split
      next h =>
        rw [← h]
        exact C.data.hr _ _ (p.atIndex k).2.1.1 (p.atIndex k).2.1.2
      · simp
  · simp [component,donation,estimate,ticket]

theorem penalty_eq (t : Act C.X C.B) :
    (C.penalty t : ℝ) = value C.ε C.T C.μ t := by
  rw [penalty,value,Rat.cast_sub,due_eq]
  congr 1
  simp only [← C.component_eq]
  cases C.donation t with
  | none => simp [component]
  | some a =>
    rw [Finset.sum_eq_single a.1]
    · simp [component,C.data.hw]
    · intro i _ h
      simp [component,h.symm]
    · simp

end
end IntervalSums.MixedPivot.Case
