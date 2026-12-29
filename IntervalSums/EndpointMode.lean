/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ExpandedPositions

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Changing the endpoint cells independently of the subdivision

The two boundary indices can be rewritten without changing the physical
origin, either length exponent or the placement of any internal mark.
A rule reads absolute coordinates, so it is independent of which
reference cut is used to store an occurrence.
-/
namespace IntervalSums
open Upper Upper.ShortHeader Upper.NamedKey Upper.NamedKey.ExpandedPositions
noncomputable section

/-- A replacement rule returns two nonnegative offsets from the origin,
measured in units of the original mesh. Its arguments are the absolute
height, origin, common width and lower ends of the two boundary cells. -/
abbrev EndpointRule := ℕ → ℝ → ℝ → ℝ → ℝ → ℕ × ℕ

inductive EndpointMode where
  | ordinary (weighted : Bool)
  | coded (rule : EndpointRule)

instance : Coe Bool EndpointMode := ⟨EndpointMode.ordinary⟩

namespace EndpointMode
variable {n m P e : ℕ}

def clip (m P i : ℕ) : Fin (2 ^ ShortHeader.budget m P) :=
  ⟨i % (2 ^ ShortHeader.budget m P),Nat.mod_lt _ (by positivity)⟩

def replace (rule : EndpointRule) (P h : ℕ) (v : View m) :=
  let p := rule h v.origin (2^v.common) v.first.lo v.last.lo
  (clip m P p.1,clip m P p.2)

def cell (o u : ℝ) (hu : 0 ≤ u) (j : Fin (2 ^ ShortHeader.budget m P)) : Anchor.Cell :=
  ⟨o + j.val * u, u, hu⟩

def adapt (mode : EndpointMode) (P h : ℕ) (v : View m) : View m :=
  match mode with
  | .ordinary _ => v
  | .coded r =>
    let p := replace r P h v
    let u := mesh P v.tag (2^v.common)
    let f := cell (m := m) (P := P) v.origin u (mesh_pos ..).le
    {v with first := f p.1, last := f p.2}

def bounds (mode : EndpointMode) (P h : ℕ) (v : View m) :=
  let w := mode.adapt P h v
  (w.first,w.last)

def recode (mode : EndpointMode) (h : ℕ) (a : ℝ) (x : Code n m P) : Code n m P :=
  match mode with
  | .ordinary _ => x
  | .coded r => (x.1,x.2.1,x.2.2.1,replace r P h (ShortHeader.decode x a))

theorem recode_read (mode : EndpointMode) (h : ℕ) (a : ℝ) (x : Code n m P) :
    ShortHeader.decode (mode.recode h a x) a = mode.adapt P h (ShortHeader.decode x a) := by
  cases mode <;> rfl

theorem physical (mode : EndpointMode) (P h : ℕ) (v : View m) :
    (mode.adapt P h v).physical P = v.physical P := by
  cases mode <;> rfl

def encode (mode : EndpointMode) (height : Fin e → Source m → ℕ)
    (v : Fin e → Source m → ℝ) (W : ShortHeader.Family n m P (ExpandedPositions.width e m)) :
    ShortHeader.Family n m P (ExpandedPositions.width e m) :=
  fun j k => match address (e := e) j k with
  | none => none
  | some (b,i) => (W j k).map (mode.recode (height b i) (v b i))

theorem read_encode (mode : EndpointMode) (height : Fin e → Source m → ℕ)
    (v : Fin e → Source m → ℝ) (W : ShortHeader.Family n m P (ExpandedPositions.width e m))
    (b : Fin e) (i : Source m) :
    ExpandedPositions.read v (mode.encode height v W) b i = (ExpandedPositions.read v W b i).map (mode.adapt P (height b i)) := by
  rw [ExpandedPositions.read,encode,address_position,ExpandedPositions.read]
  cases W (position b i) i.1 <;> simp [recode_read]

theorem encode_empty (mode : EndpointMode) (height : Fin e → Source m → ℕ)
    (v : Fin e → Source m → ℝ) (W : ShortHeader.Family n m P (ExpandedPositions.width e m))
    (b : Fin e) (i : Source m) :
    mode.encode height v W (position b i) i.1 = none ↔ W (position b i) i.1 = none := by
  simp [encode,address_position]

end EndpointMode
end
end IntervalSums

