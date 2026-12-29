/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineListing
public import IntervalSums.MachineGramRequest
public import IntervalSums.UniformKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating the header keys of the scalar LP

The direct branch stores the two offsets in addition to the public
stub. In the other branch we enumerate only the stubs here. The
comparison transcripts are separate coordinates.
-/
namespace IntervalSums.Machine.GramLP
open Upper Upper.Uniform Upper.NamedKey.ExpandedPositions Words.Dimensions
open Listing
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

def tags (m : ℕ) : Listing (ShortHeader.Tag m) :=
  (fins (Full.cap m) (by unfold Full.cap; omega)).prod
    ((fins (4*Full.cap m+1) (Nat.succ_pos _)).prod (fins 4 (by decide)))

def digits (n : ℕ) : Listing (Fin (Packets.digits n)) :=
  fins (Packets.digits n) (Nat.succ_pos _)

def pairDigits (n : ℕ) := (digits n).prod (digits n)
def stubs (n m : ℕ) : Listing (Stub n m) :=
  (tags m).prod ((pairDigits n).prod (fins 5 (by decide)))

def offsets (m M : ℕ) := fins (2^ShortHeader.budget m M) (Nat.two_pow_pos _)

def codes (n m M : ℕ) : Listing (ShortHeader.Code n m M) :=
  let v := offsets m M
  (tags m).prod ((pairDigits n).prod ((fins 5 (by decide)).prod (v.prod v)))

def skeletons (n m : ℕ) : Listing (Skeleton n m 16) :=
  (stubs n m).option.grid (NamedKey.ExpandedPositions.width 16 m) (Full.cap m)

def headers (n m M : ℕ) : Listing (FullKey n m M 16) :=
  ((codes n m M).option.power (Full.cap m)).power (NamedKey.ExpandedPositions.width 16 m)

variable {ι : Type} {R n m M : ι → ℕ} {x : ι → Tape}

theorem widths (h : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => ticks (NamedKey.ExpandedPositions.width 16 (m i))) := by
  have t := tick_add h (b := fun _ => 1) (PT.const h.input _)
  exact tick_mul (a := fun _ => 4*16) (PT.const h.input _)
    ((tick_mul t t).eq (by intro i; rw [pow_two]))

theorem genTags (h : PT R x (fun i => ticks (m i))) : Generates R x (fun i => tags (m i)) := by
  have k := Catalog.cap_pt h
  have t := tick_mul (a := fun _ => 4) (PT.const h.input _) k
  have u := tick_add t (b := fun _ => 1) (PT.const h.input _)
  exact (Generates.fins (fun i => by unfold Full.cap; omega) k.countNat).prod
    ((Generates.fins (fun i => Nat.succ_pos _) u.countNat).prod
      (Generates.fixed h.input (fins 4 (by decide))))

theorem genDigits (hn : PT R x (fun i => field (n i))) :
    Generates R x (fun i => pairDigits (n i)) := by
  have t := ((PT.const hn.input (field 5)).mulNat hn).addNat
    (b := fun _ => 1) (PT.const hn.input _)
  have f := (tick_add t.tickClog (b := fun _ => 1) (PT.const hn.input _)).countNat
  have d := Generates.fins (fun _ => Nat.succ_pos _) f
  exact d.prod d

theorem genOffsets (h : PT R x (fun i => ticks (m i))) (g : PT R x (fun i => ticks (M i))) :
    Generates R x (fun i => offsets (m i) (M i)) := by
  have t := tick_add (tick_add g (Catalog.cap_pt h)) (b := fun _ => 10) (PT.const h.input _)
  have f := tick_add h (b := fun _ => 1) (PT.const h.input _)
  exact Generates.fins (fun _ => Nat.two_pow_pos _) (tick_mul t f).powTwo

theorem genCodes (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ticks (m i)))
    (g : PT R x (fun i => ticks (M i))) :
    Generates R x (fun i => codes (n i) (m i) (M i)) := by
  have v := genOffsets h g
  exact (genTags h).prod ((genDigits hn).prod
    ((Generates.fixed h.input (fins 5 (by decide))).prod (v.prod v)))

theorem genStubs (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ticks (m i))) :
    Generates R x (fun i => stubs (n i) (m i)) :=
  (genTags h).prod ((genDigits hn).prod (Generates.fixed h.input (fins 5 (by decide))))

theorem genSkeletons (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ticks (m i))) :
    Generates R x (fun i => skeletons (n i) (m i)) :=
  (genStubs hn h).option.grid (widths h) (Catalog.cap_pt h)
    (fun i => by unfold NamedKey.ExpandedPositions.width; positivity) (fun i => by unfold Full.cap; positivity)

theorem genHeaders (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ticks (m i)))
    (g : PT R x (fun i => ticks (M i))) :
    Generates R x (fun i => headers (n i) (m i) (M i)) :=
  ((genCodes hn h g).option.power (Catalog.cap_pt h)
    (fun i => by unfold Full.cap; positivity)).power (widths h) (fun i => by unfold NamedKey.ExpandedPositions.width; positivity)

end IntervalSums.Machine.GramLP
