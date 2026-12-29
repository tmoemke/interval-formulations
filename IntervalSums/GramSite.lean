/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramDistances
public import IntervalSums.GramBlocks
public import IntervalSums.UniformCoverSeed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An eight-state automaton for each physical site

The two block reads at the lower height fix both pairs of physical
endpoints, the orientation, and the distance. The remaining read
checks membership in one block at the indicated meeting height.
-/
namespace IntervalSums.Signed.Gram

open TurnRead.Physical.Direct Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Upper.NamedKey.PatternRoles

namespace Incidence

variable {n H m : ℕ} (G : Site n H m)

def source (z : Fin (2^Full.cap m)) : Prop :=
  match G.dir with
  | none => G.d.val = 0
  | some a => z.val % 2^G.d.val = residue G.d.val (!a)

instance (z : Fin (2^Full.cap m)) : Decidable (source G z) := by
  unfold source
  split <;> infer_instance

def target (z : Fin (2^Full.cap m)) : Prop :=
  match G.dir with
  | none => True
  | some a => G.d.val/2 < m ∧
    Shift.Records H G.h.val (Full.cap m) (z.val * 2^G.h.val) a G.d.val

instance (z : Fin (2^Full.cap m)) : Decidable (target G z) := by
  unfold target
  split <;> infer_instance

def height := min (G.h.val + G.d.val) (H+1)

theorem position (R : RankData n H) :
    G.Realized R ↔
      (let B := R.block G.h.val (G.src R)
       B.lo = G.lo.val ∧ B.hi = G.hi.val ∧ source G (Turns.memory _ (G.src R))) ∧
      (let C := R.block G.h.val (G.dst R)
       C.lo = G.left.val ∧ C.hi = G.right.val ∧ target G (Turns.memory _ (G.dst R))) ∧
      R.index (height G) G.left = R.index (height G) G.lo := by
  have hi :
      ((match G.dir with
      | none => G.d = singleton m ∧ G.src R = G.dst R
      | some a => 0 < G.d.val ∧ G.d.val/2 < m ∧
        (if a then G.dst R + 1 = G.src R else G.src R + 1 = G.dst R) ∧
        G.d = lookup H m G.h.val (Turns.memory _ (G.dst R)) a)) ↔
      source G (Turns.memory _ (G.src R)) ∧ target G (Turns.memory _ (G.dst R)) ∧
      R.index (height G) G.left = R.index (height G) G.lo := by
    unfold source target height
    cases G.dir with
    | none =>
      have hz : G.d = singleton m ↔ G.d.val = 0 := Fin.ext_iff
      simp only [hz,true_and]
      by_cases h : G.d.val = 0
      · rw [h,add_zero,min_eq_left (G.h.isLt.le.trans (Nat.le_refl _))]
        exact and_congr_right fun _ => eq_comm
      simp [h]
    | some a =>
      simp only [local_record,Turns.suffix G.d.isLt.le,adjacent_lookup_iff G.d a]
      refine and_congr_right fun _ => and_congr_right fun hp => ?_
      have he := hp.2.2.2.1
      rw [min_eq_left he]
      simp only [Site.dst,Site.src,RankData.index,pow_add,Nat.div_div_eq_div_mul]
  unfold Site.Realized
  dsimp only
  cases ha : G.dir <;> rw [ha] at hi <;> dsimp only at hi ⊢ <;> tauto


variable {D k : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    (turn : B → Fin (2^k))

def reader : Automaton (Decor P X δ H D W) (Bool × Bool × Bool) :=
  (blockAt turn G.lo G.h.val
    (fun l r z => if l = G.lo.val ∧ r = G.hi.val ∧ source G z then 1 else 0)).tensor
      ((blockAt turn G.left G.h.val
        (fun l r z => if l = G.left.val ∧ r = G.right.val ∧ target G z then 1 else 0)).tensor
        (blockAt turn G.lo (height G)
          (fun l r (_ : Fin (2^Full.cap m)) => if l ≤ G.left.val ∧ G.left.val ≤ r then 1 else 0)))

theorem reader_value {x : Flow.Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x)
    {R : RankData n H} (hr : ∀ i, TurnRead.rank x i = R.r i)
    (hw : TurnRead.Carries W turn) (hk : Full.cap m ≤ k) :
    ((reader G turn).value x : ℝ) = G.flag R := by
  classical
  rw [reader,tensor_value,tensor_value,
    blockAt_value turn G.lo _ _ hx hr hw hk G.h.isLt.le,
    blockAt_value turn G.left _ _ hx hr hw hk G.h.isLt.le,
    sameAt_value turn G.lo (height G) hx hr hw hk (min_le_right _ _) G.left,
    Site.flag,position G]
  simp only [Site.dst,Site.src,ite_mul,one_mul,zero_mul,
    apply_ite (fun x : ℚ => (x : ℝ)),Rat.cast_one,Rat.cast_zero]
  split_ifs <;> first | rfl | exfalso; tauto

end Incidence
end IntervalSums.Signed.Gram
