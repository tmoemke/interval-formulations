/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedAddress

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a distance record from the stored turn bits

A finite scan chooses the least matching positive distance strictly
below the cap. Uniqueness of directional records makes this agree
with the selected value in the geometric specification.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Upper.NamedKey TurnRead.Physical

def lookup (H m h : ℕ) (u : Fin (2^Full.cap m)) (a : Bool) : Fin (Full.cap m) :=
  let s := univ.filter (fun k : Fin (Full.cap m) =>
    Shift.Records H h (Full.cap m) (u.val * 2^h) a k.val)
  if e : s.Nonempty then s.min' e else PatternRoles.singleton m

theorem lookup_eq (H m h : ℕ) (u : Fin (2^Full.cap m)) (a : Bool) :
    lookup H m h u a = PatternRoles.lookup H m h u a := by
  let s := univ.filter (fun k : Fin (Full.cap m) =>
    Shift.Records H h (Full.cap m) (u.val * 2^h) a k.val)
  unfold lookup PatternRoles.lookup
  dsimp only
  split
  · rename_i e
    have hu := (mem_filter.mp (s.min'_mem e)).2
    split
    · rename_i e'
      exact Fin.ext (Shift.Records.unique hu e'.choose_spec)
    · rename_i e'
      exact (e' ⟨_,hu⟩).elim
  · rename_i e
    split
    · rename_i e'
      exact (e ⟨_,mem_filter.mpr ⟨mem_univ _,e'.choose_spec⟩⟩).elim
    · rfl

def distance (H m h : ℕ) (u : Fin (2^Full.cap m))
    (sel : Bool → Option Bool) (a : Bool) :=
  if sel a = some true then lookup H m h u a else PatternRoles.singleton m

def bands (H m h : ℕ) (u : Fin (2^Full.cap m)) (sel : Bool → Option Bool) :=
  min (m - (distance H m h u sel false).val/2)
      (m - (distance H m h u sel true).val/2)

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) (z : Z)
    (m : ℕ) (u : Fin (2^Full.cap m)) (sel : Bool → Option Bool)

theorem distance_eq (a : Bool) :
    distance V.H m (RankData.level P (Scale.levels P V) z) u sel a =
      Direct.distance P V z m u sel a := by
  rw [distance,lookup_eq]
  rfl

theorem bands_eq :
    bands V.H m (RankData.level P (Scale.levels P V) z) u sel =
      Direct.bands P V z m u sel := by
  rw [bands,distance_eq,distance_eq]
  rfl

end IntervalSums.Signed.Gram.Raw
