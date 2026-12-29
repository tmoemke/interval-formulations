/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockFold
public import IntervalSums.OrdinaryLP
public import IntervalSums.MeetingPacket

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Folding over an ordinary derivation

The erased tree forgets the successive zero arcs inside a leaf. We count
a height-zero block only on the edge entering it. For outputs independent
of the absolute rank index, this yields a local additive cost on precisely
the ordinary transition grammar, without augmenting its states.
-/

namespace IntervalSums
open Finset Marks
noncomputable section

namespace Scale

variable {n H : ℕ} {ε : ℝ} {a : ℕ → ℕ} {T : Tree}
    (hp : Tree.Permitted (digits ε) (ε/8) a n H T)

theorem decoded_subtree {e j : ℕ} (he : e ≤ H+1) (hj : j ∈ (decoded hp).occupied e) :
    let B := (decoded hp).block e j
    Tree.Valid B.rank (T.descend (H+1) e j) e B.lo (B.hi+1) B.origin :=
  (decoded hp).subtree_valid (hp.1.valid 0) (fun _ => rfl) he hj

theorem decoded_foldWith (f : Tree.BlockCost) :
    let X := decoded hp
    (∑ e ∈ range (H+2), ∑ j ∈ X.occupied e,
      f (T.descend (H+1) e j) e j (X.block e j).lo ((X.block e j).hi+1)) =
      T.foldWith f (H+1) 0 0 (n+1) :=
  (decoded hp).sum_foldWith (hp.1.valid 0) (fun _ => rfl) f

theorem decoded_blockFold (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    let X := decoded hp
    (∑ e ∈ range (H+2), ∑ j ∈ X.occupied e,
      f e j (X.block e j).lo ((X.block e j).hi+1)) =
      T.blockFold f (H+1) 0 0 (n+1) :=
  (decoded hp).sum_blockFold (hp.1.valid 0) (fun _ => rfl) f

/-- At the actual subtree, the packet has precisely the requested mark law. -/
theorem decoded_meeting {h k i j : ℕ} (he : h+k ≤ H+1)
    (hi : i ∈ (decoded hp).occupied h) (ha : i / 2^k = j)
    {B : Type} (read : ℕ → ℕ → B) (claim : ℕ → B) (d : ℕ) :
    let X := decoded hp
    let M := X.block (h+k) j
    Route.packet (Route.threshold h d (i % 2^k)) read claim
      (T.descend (H+1) (h+k) j) (k+d) (h+k) M.lo (M.hi+1) 0 (range (2^d+1)) ↔
      ∀ ν ≤ 2^d, claim ν = read ν ((X.block h i).mark (2^d) ν) := by
  have hj := (decoded hp).ancestor_mem hi k
  rw [ha] at hj
  exact Route.meeting _ read claim hi ha d (decoded_subtree hp he hj)

end Scale

namespace Ordinary
variable {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {s : State n H D S} {y : Flow.Tree (Tuple P X δ H D)}

def blockValue (f : ℕ → ℕ → ℕ → ℝ) (s : State n H D S) :=
  if s.lo.val < s.hi.val+1 then f s.level.val s.lo.val (s.hi.val+1) else 0

def leafValue (f : ℕ → ℕ → ℕ → ℝ) (s : State n H D S) :=
  if s.level.val = 0 then blockValue f s else 0

def blockEmit (f : ℕ → ℕ → ℕ → ℝ) (t : Tuple P X δ H D) : ℝ :=
  if (src t).level.val = 0 then 0
  else blockValue f (src t) + (kids t).sum (leafValue f)

theorem zero_blockEmit (hy : (grammar P X δ H D).Valid s y)
    (f : ℕ → ℕ → ℕ → ℝ) (h : s.level.val = 0) : y.total (blockEmit f) = 0 := by
  induction hy with
  | leaf t _ =>
    change (src t).level.val = 0 at h
    rw [Flow.Tree.total, blockEmit, if_pos h]
  | unary t he _ ih =>
    change (src t).level.val = 0 at h
    rw [Flow.Tree.total, blockEmit, if_pos h, zero_add]
    apply ih
    obtain ⟨⟨a,m,k⟩,ht⟩ := t
    change a.level.val = 0 at h
    change k = .unary _ at he
    subst k
    dsimp only at ht
    cases ht with
    | step i b v ha low inside g hv => exact hv
    | left _ _ | right _ _ => omega
  | split t he _ _ _ _ =>
    obtain ⟨⟨a,m,k⟩,ht⟩ := t
    change a.level.val = 0 at h
    change k = .split _ _ at he
    subst k
    dsimp only at ht
    cases ht with
    | split => omega

theorem erase_blockEmit (hy : (grammar P X δ H D).Valid s y)
    (f : ℕ → ℕ → ℕ → ℝ) (j : ℕ) :
    (erase y).blockFold (fun h _ => f h) s.level.val j s.lo.val (s.hi.val+1) =
      y.total (blockEmit f) + leafValue f s := by
  unfold Tree.blockFold
  induction hy generalizing j with
  | leaf t he =>
    obtain ⟨⟨a,m,k⟩,ht⟩ := t
    change k = .leaf at he
    subst k
    dsimp only at ht
    cases ht with
    | stop h =>
      simp only [erase, Tree.foldWith, grammar, src, Flow.Tree.total, blockEmit,
        h, if_true, zero_add, leafValue, blockValue]
  | unary t he hv ih =>
    obtain ⟨⟨a,m,k⟩,ht⟩ := t
    change k = .unary _ at he
    subst k
    dsimp only at ht
    cases ht with
    | step i b v h low inside g hv' =>
      simp only [erase, Tree.foldWith, grammar, src, Flow.Tree.total, blockEmit,
        h, if_true, zero_add, leafValue, blockValue, zero_blockEmit hv f hv']
    | left v h l u =>
      simp only [erase, grammar, src, Tree.foldWith, h,
        Nat.add_sub_cancel, add_zero, Flow.Tree.total, blockEmit, Nat.succ_ne_zero,
        if_false, Flow.Branch.sum]
      rw [← l, ← u, ih]
      simp only [leafValue, blockValue, h, ← l, ← u, Nat.succ_ne_zero, if_false]
      ring
    | right v h l u =>
      simp only [erase, grammar, src, Tree.foldWith, h,
        Nat.add_sub_cancel, zero_add, Flow.Tree.total, blockEmit, Nat.succ_ne_zero,
        if_false, Flow.Branch.sum]
      rw [← l, ← u, ih]
      simp only [leafValue, blockValue, h, ← l, ← u, Nat.succ_ne_zero, if_false]
      ring
  | split t he _ _ ihL ihR =>
    obtain ⟨⟨a,m,k⟩,ht⟩ := t
    change k = .split _ _ at he
    subst k
    dsimp only at ht
    cases ht with
    | split i b v u h hu l r hs ht =>
      simp only [erase, grammar, src, Tree.foldWith, h, Nat.add_sub_cancel,
        Flow.Tree.total, blockEmit, Nat.succ_ne_zero, if_false, Flow.Branch.sum]
      have hL := ihL (2*j)
      have hR := ihR (2*j+1)
      rw [l,hs,Fin.val_castSucc] at hL
      rw [r,ht,hu,Fin.val_succ] at hR
      rw [hL,hR]
      simp only [leafValue, blockValue, h, Nat.succ_ne_zero, if_false]
      ring

theorem accepted_blockEmit (hy : (grammar P X δ H D).Accepted y)
    (f : ℕ → ℕ → ℕ → ℝ) :
    (erase y).blockFold (fun h _ => f h) (H+1) 0 0 (n+1) = y.total (blockEmit f) := by
  obtain ⟨⟨hh,hl,hu,_,_⟩,hv⟩ := hy
  have he := erase_blockEmit hv f 0
  simpa only [hh,hl,hu,Fin.val_zero,Fin.val_last,leafValue,Nat.succ_ne_zero,if_false,add_zero]
    using he

variable {ε : ℝ} [Fintype I] (P : Instance n A S I Z) (U : Scale.Reduction n (Scale.scales P) ε)
    {w : Flow.Tree (OrdinaryTuple P U)}

/-- Every accepted derivation supplies the canonical block sum, and the
same subtrees satisfy every mark verifier at every occupied meeting. -/
theorem sum_blocks (hw : (ordinary P U).Accepted w) :
    ∃ x : AcceptedWord P, ∃ hp : Scale.permitted P U x.val (erase w),
      (∀ f : ℕ → ℕ → ℕ → ℕ → ℝ,
        let R := Scale.decoded hp
        (∑ e ∈ range (U.H+2), ∑ j ∈ R.occupied e,
          f e j (R.block e j).lo ((R.block e j).hi+1)) =
          (erase w).blockFold f (U.H+1) 0 0 (n+1)) ∧
      (∀ e ≤ U.H+1, ∀ j ∈ (Scale.decoded hp).occupied e,
        let B := (Scale.decoded hp).block e j
        Tree.Valid B.rank ((erase w).descend (U.H+1) e j) e B.lo (B.hi+1) B.origin) ∧
      (∀ f : ℕ → ℕ → ℕ → ℝ,
        let R := Scale.decoded hp
        (∑ e ∈ range (U.H+2), ∑ j ∈ R.occupied e,
          f e (R.block e j).lo ((R.block e j).hi+1)) = w.total (blockEmit f)) := by
  obtain ⟨x,hx,hp,_⟩ := sound hw
  refine ⟨⟨x,hx⟩,hp,Scale.decoded_blockFold hp,fun _ he _ hj => Scale.decoded_subtree hp he hj,
    fun f => ?_⟩
  exact (Scale.decoded_blockFold hp (fun h _ => f h)).trans (accepted_blockEmit hw f)

end Ordinary
end
end IntervalSums
