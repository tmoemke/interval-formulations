/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairPointBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite alphabet common to all header classes on an edge

Use the physical header as the index of the transcript. The index ranges
over the image of the finite catalogue, so two occurrences can send
exactly the same letter without naming either of the two tuples.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical Finset Flow Flow.System Origin Draw
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P : ℕ} {k k' : Fin (Full.cap m)} {Ω J : Type} [Fintype J]
    (A : J → Origin P Ω k) (B : J → Origin P Ω k')
    (p p' : Policy) (a : Scope k) (a' : Scope k')

def imageHeaders := univ.image (fun i => (A i).H)

abbrev Letter :=
  Σ h : ↥(imageHeaders A), Verification (row k a.level) h.val P k.val a.K

def letter (i : J) (z : (A i).Trace a) : Letter A a :=
  ⟨⟨(A i).H,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,z⟩

theorem letter_eq {i j : J} {ω : Ω} (h : (A i).point ω = (A j).point ω) :
    letter A a i ((A i).scan p a ω) = letter A a j ((A j).scan p a ω) :=
  Sigma.ext (Subtype.ext (congrArg (fun u => u.H) h)) (Origin.scan_eq h p a)

abbrev Message := Option (Letter A a × Letter B a')

def write (i : J) (z : Data (A i) (B i) a a') :=
  (letter A a i z.1,letter B a' i z.2)

theorem write_eq {i j : J} {ω : Ω} (h : (A i).point ω = (A j).point ω)
    (h' : (B i).point ω = (B j).point ω) :
    write A B a a' i (selected (A i) (B i) p p' a a' ω) =
      write A B a a' j (selected (A j) (B j) p p' a a' ω) :=
  Prod.ext (letter_eq A p a h) (letter_eq B p' a' h')

theorem finite_wire (X : Type) [Fintype X] (q l : ℕ) :
    Finite (Wire (Message A B a a') X (m+1) q l) := by
  unfold Message Letter Wire
  infer_instance

variable {s : Scope k} {s' : Scope k'} (h : a.K ⊆ s.K) (h' : a'.K ⊆ s'.K)

def upper (j : Bool) (i : J) (z : Data (A i) (B i) s s') (port : Port) : Message A B a a' :=
  if port = Wire.side j then
    (transfer (A i) (B i) s a s' a' h h' z).map (write A B a a' i)
  else none

def lower (i : J) (z : Data (A i) (B i) a a') (port : Port) : Message A B a a' :=
  if port = .source then some (write A B a a' i z) else none

theorem read_eq (j : Bool) {i i' : J} {ω : Ω} (hA : (A i).point ω = (A i').point ω)
    (hB : (B i).point ω = (B i').point ω) :
    upper A B a a' h h' j i (selected (A i) (B i) p p' s s' ω) (Wire.side j) =
    lower A B a a' i' (selected (A i') (B i') p p' a a' ω) .source := by
  rw [upper,if_pos rfl,transfer_selected,Option.map_some,lower,if_pos rfl,
    write_eq A B p p' a a' hA hB]

end
end IntervalSums.Upper.NamedKey.GridFit.Target
