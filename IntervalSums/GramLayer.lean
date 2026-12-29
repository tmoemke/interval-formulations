/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramUnder
public import IntervalSums.SourceReserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Assembling verification and grid automata in the installed layers

The tests use only the physical rows. The comparison policy, which is
selected later, need not be represented in the state.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical PatternRoles Signed.Gram Comparison.Pivot Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P e : ℕ} {Ω T R Z : Type} {H : PhysicalHeaders m} {i : Source m}
    {k : Fin (Full.cap m)} (x : Ω → Flow.Tree T) (g : Ω → Prop)

def rowBits {a : ℕ} (B : Allocation a) := 4 * walks B.selected B.excess
def slotBits (i : Source m) := rowBits (RawRole.allocation (family m) i.2)

def Holder.Readable (C : Holder m P Ω H i) :=
  ∀ c, Under x g (slotBits i) (fun ω => C.row ω c)

def Layer.Readable (A : Layer m P Ω Z) :=
  ∀ i, Holder.Readable x g (A.atCell i).data

def Origin.Readable (A : Origin P Ω k) :=
  ∀ B : Allocation (m-k.val/2), 0 < B.selected →
    ∀ c, Under x g (rowBits B) (fun ω =>
      physical B A.H A.W A.hz A.seed ω c)

theorem readable_blank (H : PhysicalHeaders m) (i : Source m) :
    Holder.Readable x g (Holder.blank (P := P) H i) := by
  intro c
  unfold Holder.blank
  dsimp only [unused]
  exact Under.indicator _

theorem readable_single (a : CellRead P Ω Z H i) (h : Holder.Readable x g a.data) :
    Layer.Readable x g (Layer.single a) := by
  intro j
  by_cases he : j = i
  · subst j
    rw [Layer.single_at]
    exact h
  have hh : (Layer.single a).atCell j = CellRead.blank H j := Function.update_of_ne he _ _
  rw [hh]
  exact readable_blank x g H j

private theorem read_heq {C C' : Type} {a : Ω → Option C → ℝ} {a' : Ω → Option C' → ℝ}
    (d : ℕ) (h : C = C') (he : HEq a a') (ha : ∀ c, Under x g d (fun ω => a' ω c)) :
    ∀ c, Under x g d (fun ω => a ω c) := by
  cases h
  rw [eq_of_heq he]
  exact ha

theorem readable_merge (f : Source m → Layer m P Ω Z)
    (hf : ∀ j, Layer.Readable x g (f j)) : Layer.Readable x g (merge f) := by
  intro j
  exact read_heq x g _ (congrArg (RawRole.allocation (family m) j.2 |>.PhysicalRow P j.1.val) (headers_at f j)) (merge_row f j) (hf j j)

theorem readable_fill (ix : R ↪ Fin e × Source m) (focus : R → Layer m P Ω Z)
    (background : Fin e → Layer m P Ω Z)
    (hf : ∀ j, Layer.Readable x g (focus j))
    (hb : ∀ b, Layer.Readable x g (background b)) (b : Fin e) :
    Layer.Readable x g (fill ix focus background b) := by
  apply readable_merge
  intro j
  by_cases he : ∃ t, ix t = (b,j)
  · obtain ⟨t,ht⟩ := he
    have hh := pick_at ix focus background t
    rw [ht] at hh
    rw [hh]
    exact hf t
  push Not at he
  rw [pick_other _ _ _ _ _ he]
  exact hb b

theorem readable_grid {j t l : ℕ} (A : Origin P Ω k)
    (hA : Origin.Readable x g A) (p : Policy) (ht : t ≤ j) (hl : l ≤ j)
    (hj : j ≤ m-k.val/2) :
    Layer.Readable x g (A.grid (Z := Z) p ht hl hj) :=
  readable_single x g _ (hA ((family m).grid k.val t l) (grid_pos ht hl hj))

theorem readable_route (r : Route m) (A : Origin P Ω r.1) (hA : Origin.Readable x g A)
    (p : Policy) (s : Origin.Scope r.1) (he : s.level = Route.level r) (take : Z → A.Trace s) :
    Layer.Readable x g (Layer.single (Route.cell r A p s he take)) := by
  apply readable_single
  rcases r with ⟨k,i|i⟩
  · rcases s with ⟨l,K,hb,hk⟩
    change l = none at he
    subst l
    exact hA (Origin.topRow k) hb
  · rcases s with ⟨l,K,hb,hk⟩
    change l = some i at he
    subst l
    exact hA ((family m).verify k i) hb

theorem readable_supply (A : Supply m P e Ω)
    (hv : ∀ b i, Origin.Readable x g (A.data b i))
    (d : Distance m) (h : ℕ) (verify : A.Y → Policy)
    (search : Reserved d h → Bool → Policy) (b : Fin e) :
    Layer.Readable x g (((A.site d h verify search).frame).atLayer b) := by
  apply readable_fill
  · intro j
    apply readable_grid
    exact hv _ _
  apply readable_fill
  · intro j
    apply readable_route
    exact hv _ _
  exact fun _ i => readable_blank x g _ i

end
end IntervalSums.Upper.NamedKey.GridFit
