/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalName
public import IntervalSums.GramRationalBatch
public import IntervalSums.GramRationalRetained

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a physical transcript test from rational coordinates

The check inspects only the recorded probes. It does not enumerate
the possible probe arguments or the answers to unrequested probes.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Transcript
open Finset Comparison.Pivot.Band Signed.Gram Flow.TreeGram.Automaton Decorated

variable {a D d f s b U : ℕ} {hU : 0 < U} (c : Cell)
    (u : Row a D d f c.real s b U) (t : Comparison.Seed U hU)

def sites : Finset ℚ :=
  letI := keptFintype (perfect a) u.1.val
  univ.biUnion (fun i => endpoints c (u.2.1.val i).path)

theorem sites_eq :
    (sites c u).image (fun t : ℚ => (t:ℝ)) = u.sites := by
  unfold sites
  rw [show keptFintype (perfect a) u.1.val =
    (inferInstance : Fintype ((perfect a).kept u.1.val)) from Subsingleton.elim _ _]
  rw [biUnion_image]
  simp only [endpoints_eq]
  rfl

abbrev Lists := Guess (perfect a).size (sites c u)

def gate (v : Lists c u) : ℚ :=
  letI := keptFintype (perfect a) u.1.val
  if ∀ i, check v a D (2^f) c i.val (u.2.1.val i) then 1 else 0

def reply (x : Comparison.Number d) (p : Option (Comparison.Probe (Comparison.steps U) ×
    Comparison.Reply)) : Bool :=
  match p with
  | none => true
  | some (q,y) => decide (y = Comparison.truthful t x q)

theorem reply_iff (x : Comparison.Number d) (p) :
    reply t x p ↔ ∀ q y, p = some (q,y) → y = Comparison.truthful t x q := by
  rcases p with _|⟨q,y⟩ <;> simp [reply]

def factor (v : Lists c u) (j : ℕ) (w : ℚ) : ℚ :=
  letI := keptFintype (perfect a) u.1.val
  if consistent v j w ∧ ∀ i : (perfect a).kept u.1.val, (perfect a).orderAt 0 i.val = j →
    ∀ l, l.1.1 = i.val →
      let e := u.2.1.val i
      reply t (raw (follow c e.path) (e.bits d) d w) (u.2.2.val l)
  then 1 else 0

theorem gate_eq (v : Lists c u) (w : u.Lists) (hv : HEq v w) :
    gate c u v = u.gate (2^f) w := by
  dsimp only [gate,Row.gate,Row.supports]
  classical
  congr 1
  apply propext
  simp only [check_eq (sites_eq c u) hv,Rat.cast_pow,Rat.cast_ofNat]

theorem factor_eq (v : Lists c u) (w : u.Lists) (hv : HEq v w) (j : ℕ) (y : ℚ) :
    factor c u t v j y = u.factor t w j y := by
  dsimp only [factor,Row.factor,Row.replies]
  classical
  congr 1
  apply propext
  simp only [consistent_eq (sites_eq c u) hv,raw_eq,follow_eq,reply_iff]

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℚ) (r : Fin (n+1)) (h l o : ℕ)

def reader : Test (Decor P X δ H E (TurnRead.rules k)) :=
  batch a r h l o (sites c u).card (gate c u) (fun v j i => factor c u t v j (T i))

theorem reader_eq :
    reader (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) c u t T r h l o =
    test (u.readerBelow t (fun i => (T i:ℝ)) r h l o) := by
  exact batch_eq a r h l o (gate' := u.gate (2^f))
    (factor' := fun w j i => u.factor t w j (T i)) (card_eq (sites_eq c u))
    (gate_eq c u) (fun v w hv j i => factor_eq c u t v w hv j (T i))

end IntervalSums.Anchor.Subdivision.Slice.Rational.Transcript
