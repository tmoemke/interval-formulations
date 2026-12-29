/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockFold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Looking up the adjacent rank bucket with six states

A dyadic interval remembers one bit for the extreme bucket facing the
other child. The second component is a pending query or its Boolean
answer. A query crosses to a sibling exactly when pending. An absent
sibling supplies the missing value, even if a more distant bucket is
occupied. No bound on the height of the first meeting is needed.
-/
namespace IntervalSums.RankData.Adjacent
open Marks

abbrev State := Bool × Option Bool

variable {n H h j l u : ℕ} {X : RankData n H} {T : Tree}
    (e : ℕ) (t : Fin (n+1)) (right missing : Bool) (p : ℕ → ℕ → Bool)

def vacant (missing : Bool) : State := (missing,some missing)

def base (missing : Bool) (p : ℕ → ℕ → Bool) (l u : ℕ) : State :=
  (if l < u then p l u else missing,none)

def merge (right : Bool) (t s : ℕ) (a b : State) : State :=
  if right then (a.1,if t < s then some (a.2.getD b.1) else b.2)
  else (b.1,if t < s then a.2 else some (b.2.getD a.1))

def inspect : Tree → ℕ → ℕ → ℕ → State
  | .gap, _, _, _ => vacant missing
  | .leaf, _, a, b => base missing p a b
  | .node s L R, d, a, b =>
    if d = e then base missing p a b
    else merge right t.val s (inspect L (d-1) a s) (inspect R (d-1) s b)

def extreme (right : Bool) (a b : ℕ) := if right then a else b-1

def next (right missing : Bool) (f : ℕ → Bool) (i : ℕ) :=
  if right then f (i+1) else if i = 0 then missing else f (i-1)

def reply (right missing : Bool) (f : ℕ → Bool) (i a b : ℕ) :=
  if (if right then i+1 = b else i = a) then none else some (next right missing f i)

private theorem merge_left (f : ℕ → Bool) {i a b c s : ℕ} {A B : State}
    (_ha : a ≤ i) (hb : i < b) (hc : b < c) (ht : t.val < s)
    (hq : A.2 = reply right missing f i a b)
    (hr : B.1 = f (extreme right b c)) :
    (merge right t.val s A B).2 = reply right missing f i a c := by
  cases right
  · simpa only [merge,Bool.false_eq_true,if_false,if_pos ht] using! hq
  simp only [merge,if_true,if_pos ht,hq,hr,reply,extreme,next]
  split_ifs with h h' <;> first | rfl | omega | simp only [Option.getD_none,h]

private theorem merge_right (f : ℕ → Bool) {i a b c s : ℕ} {A B : State}
    (ha : a < b) (hb : b ≤ i) (_hc : i < c) (ht : ¬t.val < s)
    (hq : B.2 = reply right missing f i b c)
    (hl : A.1 = f (extreme right a b)) :
    (merge right t.val s A B).2 = reply right missing f i a c := by
  cases right
  · simp only [merge,Bool.false_eq_true,if_false,if_neg ht,hq,hl,reply,extreme,next,
      if_neg (show i ≠ 0 by omega),if_neg (show i ≠ a by omega)]
    split
    · next h => rw [h]; rfl
    rfl
  simpa only [merge,if_true,if_neg ht] using! hq

noncomputable def read (X : RankData n H) (e : ℕ) (missing : Bool) (p : ℕ → ℕ → Bool) (i : ℕ) :=
  if i ∈ X.occupied e then p (X.block e i).lo ((X.block e i).hi+1) else missing

local notation "F" => read X e missing p
local notation "I" => X.index e t
local notation "A" => inspect e t right missing p

private theorem bounds (hc : X.Canonical T h j l u) (he : e ≤ h) (ht : l ≤ t.val ∧ t.val < u) :
    j * 2^(h-e) ≤ I ∧ I < (j+1) * 2^(h-e) := by
  have hh : I / 2^(h-e) = j := by
    rw [← X.index_add,Nat.add_sub_of_le he]
    exact (hc.fibre t).mpr ht
  exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hh.ge,
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_iff.mpr hh.le)⟩

private theorem base_eq (hc : X.Canonical T e j l u) :
    (base missing p l u).1 = F (extreme right (j * 2^(e-e)) ((j+1) * 2^(e-e))) ∧
    (l ≤ t.val ∧ t.val < u → (base missing p l u).2 =
      reply right missing F I (j * 2^(e-e)) ((j+1) * 2^(e-e))) := by
  simp only [base,extreme,Nat.sub_self,pow_zero,mul_one,Nat.add_sub_cancel,ite_self]
  constructor
  · unfold read
    split
    · next h =>
      have ho := hc.occupied.mpr h
      rw [if_pos ho,(hc.endpoints ho).1,(hc.endpoints ho).2]
    next h => rw [if_neg (mt hc.occupied.mp h)]
  intro ht
  simp [reply,(hc.fibre t).mpr ht]

theorem inspect_eq (hc : X.Canonical T h j l u) (he : e ≤ h) :
    (A T h l u).1 = F (extreme right (j * 2^(h-e)) ((j+1) * 2^(h-e))) ∧
    (l ≤ t.val ∧ t.val < u → (A T h l u).2 =
      reply right missing F I (j * 2^(h-e)) ((j+1) * 2^(h-e))) := by
  induction T generalizing h j l u with
  | gap =>
    have hv := hc.valid
    rw [Tree.Valid] at hv
    subst u
    refine ⟨?_,fun h => by omega⟩
    let i := extreme right (j * 2^(h-e)) ((j+1) * 2^(h-e))
    have hi : i ∉ X.occupied e := by
      intro hi
      have hh := X.ancestor_mem hi (h-e)
      have hd : i / 2^(h-e) = j := by
        have hp := Nat.two_pow_pos (h-e)
        apply Nat.div_eq_of_lt_le
        all_goals unfold i extreme; rw [Nat.succ_mul]; split <;> omega
      rw [Nat.add_sub_of_le he,hd] at hh
      exact lt_irrefl _ (hc.occupied.mp hh)
    rw [read,if_neg hi]
    rfl
  | leaf =>
    have hv := hc.valid
    cases h with
    | succ h => simp [Tree.Valid] at hv
    | zero =>
      have eh : e = 0 := by omega
      subst e
      exact base_eq _ t right missing p hc
  | node s L R ih jh =>
    cases h with
    | zero => have hv := hc.valid; simp [Tree.Valid] at hv
    | succ h =>
      rcases he.eq_or_lt with rfl | he'
      · rw [inspect,if_pos rfl]
        exact base_eq _ t right missing p hc
      have heh : e ≤ h := by omega
      have hl := ih hc.children.1 heh
      have hr := jh hc.children.2 heh
      have hd : h+1-e = h-e+1 := by omega
      have ea : j * 2^(h+1-e) = (2*j) * 2^(h-e) := by rw [hd,pow_succ]; ring
      have ec : (j+1) * 2^(h+1-e) = (2*j+1+1) * 2^(h-e) := by rw [hd,pow_succ]; ring
      rw [inspect,if_neg (ne_of_gt he'),Nat.add_sub_cancel,ea,ec]
      constructor
      · cases right
        · exact hr.1
        exact hl.1
      intro ht
      by_cases hs : t.val < s
      · have hb := bounds e t hc.children.1 heh ⟨ht.1,hs⟩
        exact merge_left t right missing F hb.1 hb.2
          (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)) hs
          (hl.2 ⟨ht.1,hs⟩) hr.1
      have hb := bounds e t hc.children.2 heh ⟨le_of_not_gt hs,ht.2⟩
      exact merge_right t right missing F
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)) hb.1 hb.2 hs
        (hr.2 ⟨le_of_not_gt hs,ht.2⟩) hl.1

theorem root_eq (hc : X.Canonical T (H+1) 0 0 (n+1)) (he : e ≤ H+1) :
    (A T (H+1) 0 (n+1)).2.getD missing = next right missing F I := by
  rw [(inspect_eq e t right missing p hc he).2 ⟨Nat.zero_le _,t.isLt⟩]
  have hb (i : ℕ) (hi : i ∈ X.occupied e) : i < 2^(H+1-e) :=
    (Nat.div_eq_zero_iff.mp (X.to_root he hi)).resolve_left (Nat.two_pow_pos _).ne'
  cases right
  · simp only [reply,Bool.false_eq_true,if_false,zero_mul,next]
    split <;> rfl
  simp only [reply,if_true,zero_add,one_mul,next]
  split
  · next h => rw [read,if_neg (fun hi => h.not_lt (hb _ hi))]; rfl
  rfl

end IntervalSums.RankData.Adjacent
