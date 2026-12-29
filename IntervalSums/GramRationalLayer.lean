/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalOffer
public import IntervalSums.UniformFamily
public import IntervalSums.GramStorage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One executable product per layer

For each physical position the padded reader can request a transcript
or omit the position. Thus the product covers all merged rows, whether
their position is assigned to verification, to a target grid or left blank.
-/
namespace IntervalSums.Signed.Gram
open Finset Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Comparison.Pivot.Band Anchor.Subdivision Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev LayerPlan (n m M : ℕ) := ∀ i : Source m, SlotPlan n M i.1

namespace LayerPlan
variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M m : ℕ}
    (p : LayerPlan n m M)

local notation "TreeLabel" => Decor P X δ H E (TurnRead.rules k)

def budget (i : Source m) := RawRole.allocation (family m) i.2

abbrev Column := ∀ i : Source m, (p i).Entry (budget i)

def read : p.Column → Test TreeLabel := jointTest (fun i => (p i).read (budget i))

local notation "run" => p.read (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)

theorem read_bits (u : p.Column) : Bits ((run) u).read :=
  joint_bits _ (fun i => (p i).read_bits _) u

theorem read_states (u : p.Column) : ((run) u).states ≤ 2 ^ layerBits m :=
  joint_states _ slotBits (fun i => (p i).read_states _) u

variable {Ω V W : Type} {e : ℕ} {F : PhysicalHeaders m} {i : Source m}
    (x : Ω → Flow.Tree (Decor P X δ H E (TurnRead.rules k))) (g : Ω → Prop)

def Handles (C : Holder m M Ω F i) :=
  ∀ c, Offered x g ((p i).read (budget i)) (fun ω => C.row ω c)

def Covers (a : Layer m M Ω W) := ∀ i, p.Handles x g (a.atCell i).data

theorem blank (F : PhysicalHeaders m) (i : Source m) :
    p.Handles x g (Holder.blank F i) := by
  classical
  intro c
  unfold Holder.blank
  dsimp only [unused]
  exact (p i).offered_const g _ x _ (ite_nonneg zero_le_one le_rfl)

private theorem offered_heq {A B : Type} {a : Ω → Option A → ℝ} {b : Ω → Option B → ℝ}
    (i : Source m) (h : A = B) (he : HEq a b)
    (hb : ∀ c, Offered x g ((p i).read (budget i)) (fun ω => b ω c)) :
    ∀ c, Offered x g ((p i).read (budget i)) (fun ω => a ω c) := by
  cases h
  rw [eq_of_heq he]
  exact hb

theorem merge_covers (f : Source m → Layer m M Ω W)
    (hf : ∀ j, p.Handles x g ((f j).atCell j).data) : p.Covers x g (merge f) := by
  intro j
  exact offered_heq p x g j
    (congrArg ((budget j).PhysicalRow M j.1.val) (headers_at f j)) (merge_row f j) (hf j)

variable (Q : Fin e → LayerPlan n m M)

theorem fill_covers (ix : V ↪ Fin e × Source m) (focus : V → Layer m M Ω W)
    (background : Fin e → Layer m M Ω W)
    (hf : ∀ j, (Q (ix j).1).Handles x g ((focus j).atCell (ix j).2).data)
    (hb : ∀ b, (Q b).Covers x g (background b)) (b : Fin e) :
    (Q b).Covers x g (fill ix focus background b) := by
  apply merge_covers
  intro j
  by_cases he : ∃ t, ix t = (b,j)
  · obtain ⟨t,ht⟩ := he
    have hh := pick_at ix focus background t
    have ha := hf t
    rw [ht] at hh ha
    rw [hh]
    exact ha
  push Not at he
  rw [pick_other _ _ _ _ _ he]
  exact hb b j

theorem grid {j t l : ℕ} {u : Fin (IntervalSums.Full.cap m)} (a : Origin M Ω u)
    (s : Policy) (ht : t ≤ j) (hl : l ≤ j) (hj : j ≤ m-u.val/2)
    (ha : (p (Origin.site u ht hl hj)).Covers g x a) :
    p.Handles x g (((a.grid (Z := W) s ht hl hj).atCell (Origin.site u ht hl hj)).data) := by
  rw [Origin.grid,Layer.single_at]
  exact ha ((family m).grid u.val t l) (grid_pos ht hl hj)

theorem route (r : PatternRoles.Route m) (a : Origin M Ω r.1)
    (s : Policy) (d : Origin.Scope r.1) (he : d.level = Route.level r) (take : W → a.Trace d)
    (ha : (p (Route.source r)).Covers g x a) :
    p.Handles x g (((Layer.single (Route.cell r a s d he take)).atCell (Route.source r)).data) := by
  rw [Layer.single_at]
  rcases r with ⟨k,i|i⟩
  · rcases d with ⟨l,K,hb,hk⟩
    change l = none at he
    subst l
    exact ha (Origin.topRow k) hb
  · rcases d with ⟨l,K,hb,hk⟩
    change l = some i at he
    subst l
    exact ha ((family m).verify k i) hb

theorem supply (A : Supply m M e Ω)
    (hv : ∀ b i, (Q b i).Covers g x (A.data b i))
    (d : Distance m) (h : ℕ) (verify : A.Y → Policy)
    (search : Reserved d h → Bool → Policy) (b : Fin e) :
    (Q b).Covers x g (((A.site d h verify search).frame).atLayer b) := by
  apply fill_covers
  · intro j
    apply grid
    exact hv _ _
  apply fill_covers
  · intro j
    apply route
    exact hv _ _
  exact fun b i => (Q b).blank x g _ i

theorem bundle (a : Bundle m M Ω) (h : ∀ i, p.Handles x g (a.2 i))
    (q : a.Rows) : Offered x g p.read (a.value q) :=
  offered_joint x g _ (fun i ω => (a.2 i).row ω (some (Upper.NamedKey.readRow _ _ q i))) (fun i => h i _)

end LayerPlan
end IntervalSums.Signed.Gram
