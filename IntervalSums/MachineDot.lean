/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDotLoop
public import IntervalSums.MachineCanonical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical rational dot products on four tapes

A single control handles every list length, including zero. The input is
the unary length followed by interleaved pairs of signed rational fields.
For one pair the machine saves the accumulator on the destination,
multiplies the two fields and adds from the opposite direction. Both
operations reduce their results. The new accumulator is again on the
input, followed by the unchanged suffix. The explicit quartic time bound
depends only on the total input length.
-/
namespace IntervalSums.Machine.Dot
open Fields Multitape SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

def update := Canonical.copy ⋄ Canonical.program .mul ⋄ rev (Canonical.program .add)

def cost (s : Nat) :=
  8*s + 11 + Canonical.stackTime .mul s + Canonical.stackTime .add (4*s+6)

theorem update_spec : Loop.Updates update step cost := by
  intro s a x y xs ys h
  refine ⟨growth a x y, ?_⟩
  have ha := encoded_upper a
  have hxy := encoded_upper (x*y)
  have hp := width_mul x y
  have hx := encoded_lower x
  have hy := encoded_lower y
  have hm := Canonical.stackTime_mono .mul
    (show (ratField x ++ ratField y).length ≤ s by omega)
  have hs := Canonical.stackTime_mono .add
    (show (ratField (x*y) ++ ratField a).length ≤ 4*s+6 by
      rw [List.length_append] at h ⊢
      omega)
  have g₁ := Canonical.copy_run a ((ratField x ++ ratField y) ++ xs) ys
  have g₂ := Canonical.run .mul x y xs (ratField a ++ ys)
  have g₃ := (Canonical.run .add (x*y) a ys xs).rev
  rw [List.append_assoc] at g₃
  exact ((g₁.seq g₂).seq g₃).mono (by unfold cost; omega)

def machine := Loop.machine update
def initial (x y : Tape) := Loop.clean (Q := update.State) .start x y
def final (x y : Tape) := Loop.clean (Q := update.State) (.output .done) x y
def time (s : Nat) := 2 * Loop.stackTime cost s

theorem time_eq (s : Nat) :
    time s = s * ((2016*s^3 + 5364*s^2 + 6464*s + 2742) +
      (2016*(4*s+6)^3 + 5490*(4*s+6)^2 + 6970*(4*s+6) + 3530) + 16*s+26) +
      18*s+38 := by
  have he : 2 * (cost s + 2) = Canonical.time .mul s + Canonical.time .add (4*s+6) +
      16*s+26 := by unfold cost Canonical.time; omega
  rw [time, Loop.stackTime, Nat.mul_add, Nat.mul_add 2, Nat.mul_left_comm 2 s, he,
    Canonical.time_eq, Canonical.time_eq]
  dsimp only
  omega

theorem run (pairs : List Pair) (xs ys : Tape) :
    ∃ t ≤ Loop.stackTime cost (input pairs).length, machine.Halts t
      (initial (input pairs ++ xs) ys) (final xs (ratField (dot pairs) ++ ys)) := by
  have h := Loop.run update update_spec pairs xs ys
  rw [fold_eq, Rat.add_zero] at h
  exact h

theorem tapes (pairs : List Pair) (xs ys : Tape) :
    ∃ t ≤ time (input pairs).length, (compile machine).Halts t
      (setup (initial (input pairs ++ xs) ys)) (setup (final xs (ratField (dot pairs) ++ ys))) := by
  obtain ⟨t, ht, h⟩ := run pairs xs ys
  exact ⟨_, Nat.mul_le_mul_left 2 ht, simulate _ h⟩

/-- All unread input and all saved output survive subroutine calls.
For a standalone calculation the first three tapes are blank on exit. -/
def Computes (pairs : List Pair) (result : Rat) : Prop :=
  let s := (input pairs).length
  let tm := compile machine
  let src := setup (initial (input pairs) [])
  ∃ t ≤ time s, tm.Halts t src (setup (final [] (ratField result))) ∧
    ∀ k ≤ t, ∀ z, tm.run k src = some z → space z.2 ≤ s + 4*time s + 4

theorem computes (pairs : List Pair) : Computes pairs (dot pairs) := by
  obtain ⟨t, ht, h⟩ := tapes pairs [] []
  rw [List.append_nil, List.append_nil] at h
  refine ⟨t, ht, h, ?_⟩
  intro k hk z hz
  have hs := (compile machine).run_space hz
  simp only [initial, Loop.clean, streams, setup, space, layout, span_strip,
    List.length_nil] at hs
  unfold space
  omega

theorem empty : Computes [] 0 := computes []

/-- Equal lengths ensure interleaving discards no entries of either vector. -/
theorem vectors (xs ys : List Rat) (h : xs.length = ys.length) :
    let pairs := xs.zip ys
    pairs.map Prod.fst = xs ∧ pairs.map Prod.snd = ys ∧
      Computes pairs ((pairs.map fun p => p.1*p.2).sum) :=
  ⟨List.map_fst_zip (Nat.le_of_eq h), List.map_snd_zip (Nat.le_of_eq h.symm), computes _⟩

end IntervalSums.Machine.Dot
