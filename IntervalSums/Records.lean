/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Family

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical cell tables and their packet checks

A vacant row is a repeated boundary, and any candidate outside the
meeting is clipped by the search. Hence the same order and size bounds
apply to every slot, even one whose decoded pattern is discarded.
-/
namespace IntervalSums.Packets
open Geometry Marks Finset Prices
noncomputable section

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ) (m : ℕ)

theorem position_mono (h k j i q : ℕ) :
    Monotone (Route.position X h k j i q) := by
  intro a b hab
  let M := X.block (h+k) j
  let C := X.block h i
  have he : C.threshold q a ≤ C.threshold q b := by
    unfold Block.threshold ceilDiv
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hab) _) _)) _
  have hb := boundary_le_iff.mp
    (Nat.le_refl (boundary M.rank M.lo (C.threshold q b) (M.hi+1)))
  exact boundary_le_iff.mpr ⟨hb.1,fun t hl hr ht => hb.2 t hl hr (ht.trans_le he)⟩

theorem ordered (h k q u : ℕ) (p : Fin 96) (i : Fin 3) :
    Monotone (scan P X w (resolution m k) h k q u p i) := by
  have hR : 0 < (resolution m k : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  let T := Grid.coord n w (Rounding.cuts P)
  let M := X.block (h+k) u
  let g := Grid.width (T (M.hi+1) - T M.lo)
  exact (Grid.cell_mono (Grid.origin g (T M.lo)) (div_pos (Grid.width_pos _) hR)).comp
    ((Grid.coord_strictMono ..).monotone.comp (position_mono X h k u (relIndex k u p i) q))

theorem bounded (h k q u : ℕ) (p : Fin 96) (i : Fin 3) (ν : ℕ) :
    scan P X w (resolution m k) h k q u p i ν < ListCode.cells m k := by
  let M := X.block (h+k) u
  let T := Grid.coord n w (Rounding.cuts P)
  let v := Route.position X h k u (relIndex k u p i) q ν
  have hv : M.lo ≤ v ∧ v ≤ M.hi+1 := boundary_bounds (Nat.le_succ_of_le M.nonempty)
  have ht : Monotone T := (Grid.coord_strictMono ..).monotone
  have he : T v - T M.lo ≤ Grid.width (T (M.hi+1)-T M.lo) :=
    (sub_le_sub_right (ht hv.2) _).trans (Grid.span_le_width _)
  rw [← Storage.grid_count]
  exact Grid.cell_lt (Grid.coord_nonneg ..) (ht hv.1) he (Grid.width_pos _)
    (Nat.ceil_pos.mpr (by positivity))

def allRecords (e a : ℕ) : Tables :=
  fun k δ => record P L X w m (e+δ) (a / 2^δ) k

theorem records_orderly (e a : ℕ) : Orderly m (allRecords P L X w m e a) := by
  constructor
  · intro k δ p i
    exact ordered P X (weight P L w (e+δ-k)) m (e+δ-k) k (Full.resolution m k) (a/2^δ) p i
  · intro k δ p i ν
    exact bounded P X (weight P L w (e+δ-k)) m (e+δ-k) k (Full.resolution m k) (a/2^δ) p i ν

theorem pack_records (e a : ℕ) :
    ∃ c : Contents m, Stores e (Turns.memory (2 * Full.cap m) a).val c
      (allRecords P L X w m e a) :=
  store m _ _ _ (records_orderly P L X w m e a)

theorem scan_iff {h k u : ℕ} {T : Tree}
    (hv : Tree.Valid (X.block (h+k) u).rank T (h+k) (X.block (h+k) u).lo
      ((X.block (h+k) u).hi+1) (X.block (h+k) u).origin)
    (p : Fin 96) (i : Fin 3) (claim : ℕ → ℕ) :
    let M := X.block (h+k) u
    let d := m-k/2
    Route.packet (Route.threshold h d (pick k 0 p i))
      (fun _ => readCell P w (resolution m k) M.lo M.hi) claim T
      (k+d) (h+k) M.lo (M.hi+1) 0 (range (2^d+1)) ↔
      ∀ ν ≤ 2^d, claim ν = scan P X w (resolution m k) h k (2^d) u p i ν := by
  intro M d
  let b := pick k 0 p i
  let j := relIndex k u p i
  have he (ν) : (X.block h j).threshold (2^d) ν =
      M.origin + Route.threshold h d b ν := by
    unfold Block.threshold Route.threshold M
    rw [X.block_origin,X.block_width,X.block_origin,pow_add]
    unfold j relIndex b
    ring
  rw [← Route.packet_shift _ _ _ _ _ _ _ _ _ _ M.origin, add_zero]
  have hz (ν) (_ : ν ∈ range (2^d+1)) :
      2^(h+k-(k+d)) ∣ M.origin + Route.threshold h d b ν - M.origin := by
    rw [Nat.add_sub_cancel_left,show h+k-(k+d) = h-d by omega,Route.threshold]
    have hb := (X.block h j).threshold_aligned (X.block_width h j) d ν
    rw [Block.threshold,Nat.add_sub_cancel_left,X.block_width] at hb
    exact dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.sub_le _ _)) _) hb
  rw [Route.valid _ _ _ _ _ _ _ _ _ _ hv hz]
  apply forall_congr'
  intro ν
  rw [mem_range,Nat.lt_succ_iff]
  apply forall_congr'
  intro _
  rw [← he]
  rfl

end
end IntervalSums.Packets
