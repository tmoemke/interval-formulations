/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridKey
public import IntervalSums.Protocol

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Finite tests for opening and handing down a grid

The two function equalities in the local rules reduce to comparisons
of integer keys. The threshold functions on the two ends of a handoff
agree identically. Only the finite list of pending claims remains.
-/
namespace IntervalSums.Protocol
open Packets Geometry Prices Marks Finset
noncomputable section

variable {n H m : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) [Fintype D] (w : D → ℝ)

def coordinate (h : ℕ) := Grid.coord n (weight P L w h) (Rounding.cuts P)

def key (b : Tag n m) (e l k δ : ℕ) : Grid.Key :=
  let T := coordinate P L w (e+δ-k)
  (getHeader b k δ).map fun z => (z.1.val,
    ⌊T l / (2:ℝ)^z.1.val⌋₊ - (if z.2 then 1 else 0))

def opening (e l u k : ℕ) : Grid.Key :=
  let T := coordinate P L w (e-k)
  let g := Grid.exponent (T u - T l)
  some (g,⌊T l / (2:ℝ)^g⌋₊)

theorem reader_key (b : Tag n m) (e l k δ : ℕ) :
    grid P L w b e l k δ =
      Grid.reader (coordinate P L w (e+δ-k)) (resolution m k) (key P L w b e l k δ) := by
  unfold grid gridRead key
  cases getHeader b k δ <;> rfl

theorem finite_open (b : Tag n m) (e l u : ℕ) (hu : 0 < u) :
    opens P L w b e l u ↔
      ∀ k < Full.cap m, k ≤ e → key P L w b e l k 0 = opening P L w e l u k := by
  unfold opens
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
  have hi := Grid.reader_injective (Grid.coord_ge n (weight P L w (e-k)) (Rounding.cuts P))
    (show 0 < resolution m k from Nat.ceil_pos.mpr (by positivity))
  rw [reader_key]
  unfold readCell
  rw [Nat.sub_add_cancel hu]
  rw [← hi.eq_iff]
  rfl

theorem finite_relay (b t : Tag n m) (e l r k δ bit : ℕ) (p : Fin 96) (i : Fin 3) :
    let g := (task P L w b (e+1) l k δ p i).down e bit
    let h := task P L w t e r k (δ+1) p i
    g.Matches h ↔
      key P L w b (e+1) l k δ = key P L w t e r k (δ+1) ∧
      g.start = h.start ∧ g.keys = h.keys ∧ ∀ j ∈ g.keys, g.claimed j = h.claimed j := by
  intro g h
  have he : e+(δ+1) = e+1+δ := by omega
  have hz : g.z = h.z := by simp only [g,h,Demand.down,task,he]
  have hf : g.fuel = h.fuel := by dsimp only [g,h,Demand.down,task]; omega
  have hr : g.grid = h.grid ↔ key P L w b (e+1) l k δ = key P L w t e r k (δ+1) := by
    change grid P L w b (e+1) l k δ = grid P L w t e r k (δ+1) ↔ _
    rw [reader_key,reader_key,he]
    exact (Grid.reader_injective (Grid.coord_ge n (weight P L w (e+1+δ-k)) (Rounding.cuts P))
      (show 0 < resolution m k from Nat.ceil_pos.mpr (by positivity))).eq_iff
  exact ⟨fun a => ⟨hr.mp a.grid,a.start,a.keys,a.claims⟩,
    fun a => ⟨hz,hr.mpr a.1,hf,a.2.1,a.2.2.1,a.2.2.2⟩⟩

end
end IntervalSums.Protocol
