/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceScope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restrict a source to the current word and shift

Headers classify words separately at each tuple. Two incident tuples may
fill their unused entries differently. Equality of the physical witnesses
and seed on the present word is sufficient for all their readouts.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Anchor.Subdivision Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096

variable {m P : ℕ} {k : Fin (Full.cap m)} {Ω Ω' : Type}

def point (A : Origin P Ω k) (ω : Ω) : Origin P Unit k :=
  ⟨A.H, fun _ => A.z ω, fun _ => A.g ω, fun _ => A.W ω, fun _ => A.hz ω, A.seed⟩

theorem vector_eq {A : Origin P Ω k} {B : Origin P Ω' k} {ω : Ω} {ω' : Ω'}
    (h : A.point ω = B.point ω') (p : Policy) : A.vector p ω = B.vector p ω' :=
  congrArg (fun X => X.vector p ()) h

theorem scan_eq {A : Origin P Ω k} {B : Origin P Ω' k} {ω : Ω} {ω' : Ω'}
    (h : A.point ω = B.point ω') (p : Policy) (s : Scope k) :
    HEq (A.scan p s ω) (B.scan p s ω') :=
  show HEq ((A.point ω).scan p s ()) ((B.point ω').scan p s ()) by rw [h]

/- A single physical subdivision at a fixed header. -/
set_option genInjectivity false in
structure AtHeader (P : ℕ) (k : Fin (Full.cap m)) (H : PhysicalHeader) where
  z : ℕ → ℝ
  g : ℝ
  W : Anchor.Subdivision.Witness z (D P k.val) (m-k.val/2) H.d H.f
    (Comparison.Pivot.Band.perfect (m-k.val/2)).size g H.c
  hz : Monotone z

def chunk (A : Origin P Unit k) : AtHeader P k A.H := ⟨A.z (),A.g (),A.W (),A.hz ()⟩

def join {H : PhysicalHeader} (F : Ω → AtHeader P k H)
    (b : Comparison.Seed (U P k.val) (pos_U P k.val)) : Origin P Ω k :=
  ⟨H,fun ω => (F ω).z,fun ω => (F ω).g,fun ω => (F ω).W,fun ω => (F ω).hz,b⟩

theorem point_join {H : PhysicalHeader} (F : Ω → AtHeader P k H)
    (b : Comparison.Seed (U P k.val) (pos_U P k.val)) (ω : Ω) :
    (join F b).point ω = join (fun _ : Unit => F ω) b := rfl

theorem join_chunk (A : Origin P Unit k) {H : PhysicalHeader} (h : A.H = H) :
    join (fun _ : Unit => (h ▸ A.chunk : AtHeader P k H)) A.seed = A := by
  cases h
  rfl

variable (F : Ω → Origin P Unit k) (R : Origin P Unit k)
    (ready : Ω → Prop) (hH : ∀ ω, ready ω → (F ω).H = R.H)

/-- Fill a header class with genuine witnesses on its support and
one representative elsewhere. Only the representative supplies the seed. -/
def extend : Origin P Ω k :=
  join (fun ω => if h : ready ω then (hH ω h ▸ (F ω).chunk : AtHeader P k R.H)
    else R.chunk) R.seed

theorem point_extend (ω : Ω) (hr : ready ω) (hs : (F ω).seed = R.seed) :
    (extend F R ready hH).point ω = F ω := by
  rw [extend,point_join,dif_pos hr,← hs]
  exact join_chunk _ (hH ω hr)

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
