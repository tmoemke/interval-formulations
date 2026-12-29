/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EndpointMode
public import IntervalSums.SourcePoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical sources from the packed rank blocks

Choose the subdivision once as a function of the source and the shared
span. The local cut, the relative height and the orientation of a copy
are deliberately absent from this choice. At a fixed header we combine
the actual subdivisions on its support into a single source. The filler
for an empty class needs no occupied tuple or accepted word.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions
open Classical ShortHeader GridFit Anchor Anchor.Subdivision
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m P e : ℕ} {Ω : Type} {k : Fin (Full.cap m)}

def canonical (k : Fin (Full.cap m)) (seed : PhysicalSeeds m P)
    (T : ℕ → ℝ) (ht : Separated T) (hz : 0 ≤ T 0) (B : Marks.Block)
    (g : ℝ) (hg : T (B.hi+1) - T B.lo ≤ g) : Origin P Unit k where
  H := (absolute P (k,0,0) (T B.lo) (T (B.hi+1)) g).physical P
  z _ := coords B (m-k.val/2) T
  g _ := Grid.width g
  W _ := Classical.choice (witness P (k,0,0) B T ht
    (hz.trans (ht.strict.monotone (Nat.zero_le _))) hg)
  hz _ := coords_mono B _ ht
  seed := seed k

def dummy (k : Fin (Full.cap m)) (seed : PhysicalSeeds m P) : Origin P Unit k :=
  canonical k seed (fun j => (j:ℝ)) (by intro j; simp) (by simp)
    ⟨fun _ => 0,0,0,0,1,le_rfl,fun _ _ _ _ _ => le_rfl,fun _ _ _ => ⟨le_rfl,by simp⟩⟩
    1 (by simp)

variable (T : ℕ → ℝ) (ht : Separated T) (hz : 0 ≤ T 0)
    (seed : PhysicalSeeds m P) {t t' : ℕ}

def Touching.origin (a : Touching n k t) : Origin P Unit k :=
  canonical k seed T ht hz a.source (a.span T) (le_max_left ..)

theorem Touching.origin_eq (a : Touching n k t) (b : Touching n k t')
    (hs : a.source = b.source) (hg : a.span T = b.span T) :
    a.origin T ht hz seed = b.origin T ht hz seed := by
  unfold Touching.origin
  congr

/-- Each physical site can use the coordinate system of its own height.
The reference cut is fixed for the tuple. The blocks depend on the word. -/
structure Placement (n m e : ℕ) (Ω : Type) where
  mode : EndpointMode
  height : Fin e → Source m → ℕ
  coord : Fin e → Source m → ℕ → ℝ
  sep : ∀ b i, Separated (coord b i)
  zero : ∀ b i, 0 ≤ coord b i 0
  stop : ∀ b i, coord b i (n+1) ≤ 5*n
  ref : Fin e → Source m → ℕ
  block : Ω → ∀ b i, Option (Touching n i.1 (ref b i))

namespace Placement

variable (d : Placement n m e Ω) (w : Context n m P (width e m)) (b : Fin e) (i : Source m)

def entry (ω : Ω) (b : Fin e) (i : Source m) :=
  (d.block ω b i).map (fun a =>
    a.occurrence (d.coord b i) (d.sep b i) (d.zero b i) (d.stop b i))

def choose (P : ℕ) (ω : Ω) :=
  d.mode.encode d.height (fun b i => d.coord b i (d.ref b i)) <|
    pack (fun b i => d.coord b i (d.ref b i)) (d.entry ω) P

def sample (ω : Ω) : Origin P Unit i.1 :=
  ((d.block ω b i).map (fun a => a.origin (d.coord b i) (d.sep b i) (d.zero b i) w.2)).getD (dummy i.1 w.2)

/-- Internal positions use just the physical subdivision. Conditioning on
the endpoint codes as well would unnecessarily distinguish equal rows. -/
def ready (ω : Ω) : Prop :=
  (read (fun b i => d.coord b i (d.ref b i)) w.1 b i).map (fun V => V.physical P) =
      some (d.sample w b i ω).H

theorem decoded {ω : Ω} (h : w.1 = d.choose P ω ∧ (d.block ω b i).isSome) :
    (read (fun b i => d.coord b i (d.ref b i)) w.1 b i).map (fun V => V.physical P) =
      some (d.sample w b i ω).H := by
  obtain ⟨hw,ha⟩ := h
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ha
  rw [hw,choose,EndpointMode.read_encode,decode_pack,sample,entry,ha]
  simp only [Option.map_some,Option.getD_some,Touching.view,EndpointMode.physical]
  rfl

theorem seed_eq (ω : Ω) : (d.sample w b i ω).seed = w.2 i.1 := by
  unfold sample
  cases d.block ω b i <;> rfl

theorem exists_origin :
    ∃ A : Origin P Ω i.1, A.seed = w.2 i.1 ∧
      (∀ ω, d.ready w b i ω → A.point ω = d.sample w b i ω) ∧
      ∀ ω ξ, ¬d.ready w b i ω → ¬d.ready w b i ξ → A.point ω = A.point ξ := by
  by_cases h : ∃ ω, d.ready w b i ω
  · obtain ⟨u,hu⟩ := h
    have hh : ∀ ω, d.ready w b i ω → (d.sample w b i ω).H = (d.sample w b i u).H :=
      fun ω hω => Option.some.inj (Eq.trans (Eq.symm hω) hu)
    refine ⟨Origin.extend _ _ _ hh,d.seed_eq w b i u,fun ω hω =>
      Origin.point_extend _ _ _ hh ω hω ((d.seed_eq w b i ω).trans (d.seed_eq w b i u).symm),?_⟩
    intro ω ξ hω hξ
    rw [Origin.extend,Origin.point_join,Origin.point_join,dif_neg hω,dif_neg hξ]
  · exact ⟨Origin.join (fun _ => (dummy i.1 w.2).chunk) (w.2 i.1),rfl,
      fun ω hω => (h ⟨ω,hω⟩).elim,fun _ _ _ _ => rfl⟩

def data := (d.exists_origin w b i).choose

theorem data_seed : (d.data w b i).seed = w.2 i.1 := (d.exists_origin w b i).choose_spec.1

theorem present (ω : Ω) (hw : w.1 = d.choose P ω)
    (a : Touching n i.1 (d.ref b i)) (ha : d.block ω b i = some a) :
    (d.data w b i).point ω = a.origin (d.coord b i) (d.sep b i) (d.zero b i) w.2 := by
  have hr : d.ready w b i ω := d.decoded w b i ⟨hw,by simp [ha]⟩
  rw [data,(d.exists_origin w b i).choose_spec.2.1 ω hr,sample,ha]
  rfl

/-- Copies may use different local references, relative heights, tags,
layers, roles and short codes. The canonical source and its common
span determine the complete subdivision, including all ties. -/
theorem point_eq (d' : Placement n m e Ω) (w' : Context n m P (width e m))
    (b' : Fin e) (j j' : RawRole m k) (ω : Ω)
    (hw : w.1 = d.choose P ω) (hw' : w'.1 = d'.choose P ω)
    (hseed : w.2 = w'.2) (hc : d.coord b ⟨k,j⟩ = d'.coord b' ⟨k,j'⟩)
    (a : Touching n k (d.ref b ⟨k,j⟩)) (a' : Touching n k (d'.ref b' ⟨k,j'⟩))
    (ha : d.block ω b ⟨k,j⟩ = some a) (ha' : d'.block ω b' ⟨k,j'⟩ = some a')
    (hs : a.source = a'.source) (hg : a.span (d.coord b ⟨k,j⟩) = a'.span (d'.coord b' ⟨k,j'⟩)) :
    (d.data w b ⟨k,j⟩).point ω = (d'.data w' b' ⟨k,j'⟩).point ω := by
  rw [d.present w b _ ω hw a ha,d'.present w' b' _ ω hw' a' ha',hseed]
  unfold Touching.origin
  congr

end Placement
end
end IntervalSums.Upper.NamedKey.ExpandedPositions
