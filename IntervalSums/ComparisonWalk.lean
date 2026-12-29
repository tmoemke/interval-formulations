/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A comparison walk that tolerates faulty steps

The balanced part is padded to a power of two. Tests beyond the last
bit always return false. A stack records the path from the root, and
taking a child of a singleton simply pushes another copy of it.
-/

namespace IntervalSums.Comparison

structure Cell where
  start : ℕ
  level : ℕ

namespace Cell

def stop (c : Cell) := c.start + 2^c.level
def mid (c : Cell) := c.start + 2^(c.level-1)
def Contains (c : Cell) (v : ℕ) : Prop := c.start ≤ v ∧ v < c.stop

instance (c : Cell) (v : ℕ) : Decidable (c.Contains v) := by unfold Contains; infer_instance

def child (c : Cell) (b : Bool) : Cell :=
  if c.level = 0 then c else ⟨if b then c.mid else c.start,c.level-1⟩

theorem child_contains {c : Cell} {v : ℕ} (h : c.Contains v) :
    (c.child (decide (c.mid ≤ v))).Contains v := by
  by_cases hc : c.level = 0
  · simpa [child,hc]
  have hw : 2^c.level = 2^(c.level-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  unfold Contains stop at h
  by_cases hm : c.mid ≤ v <;> simp [child,hc,hm,Contains,stop] <;> unfold mid at * <;> omega

end Cell

abbrev State := List Cell
abbrev Outcomes := Bool × Bool × Bool

def current (h : ℕ) (s : State) := s.headD ⟨0,h⟩

def step (h : ℕ) (s : State) (o : Outcomes) :=
  if o.1 && !o.2.1 then (current h s).child o.2.2 :: s else s.tail

def exactTests (v : ℕ) (c : Cell) : Outcomes :=
  (decide (c.start ≤ v),decide (c.stop ≤ v),decide (c.mid ≤ v))

def potential (v : ℕ) : State → ℤ
  | [] => 0
  | c::s => potential v s + if c.Contains v then 1 else -1

inductive Valid (h : ℕ) : State → Prop
  | root : Valid h []
  | next {s} : Valid h s → ∀ b, Valid h ((current h s).child b :: s)

variable {h v : ℕ} {s : State}

theorem Valid.tail (hs : Valid h s) : Valid h s.tail := by
  cases hs with
  | root => exact .root
  | next hs _ => exact hs

theorem Valid.step (hs : Valid h s) (o : Outcomes) : Valid h (step h s o) := by
  unfold Comparison.step
  split
  · exact .next hs _
  exact hs.tail

theorem lower_step (h v : ℕ) (s : State) (o : Outcomes) :
    potential v s - 1 ≤ potential v (step h s o) := by
  unfold step
  split
  · rw [potential]
    split <;> omega
  cases s with
  | nil => simp
  | cons c s =>
    simp only [List.tail_cons,potential]
    split <;> omega

theorem correct_step (hv : v < 2^h) (s : State) :
    potential v (step h s (exactTests v (current h s))) = potential v s + 1 := by
  have check : ((exactTests v (current h s)).1 && !(exactTests v (current h s)).2.1) = true
      ↔ (current h s).Contains v := by simp [exactTests,Cell.Contains]
  unfold step
  split
  · rw [potential]
    simp only [exactTests,if_pos (Cell.child_contains (check.mp ‹_›))]
  have hn : ¬ (current h s).Contains v := mt check.mpr ‹_›
  cases s with
  | nil => exact (hn ⟨Nat.zero_le _,by simpa [current,Cell.stop] using hv⟩).elim
  | cons c s =>
    change ¬ c.Contains v at hn
    simp [potential,hn]

/-- At height h, potential at least h forces the correct singleton.
Before reaching the chains the potential plus remaining height is at
most h. -/
theorem Valid.invariant (hs : Valid h s) (hv : v < 2^h) :
    ((current h s).level = 0 ∨ potential v s + (current h s).level ≤ h) ∧
    (h ≤ potential v s → (current h s).level = 0 ∧ (current h s).Contains v) := by
  induction hs with
  | root =>
    simp [current,potential,Cell.Contains,Cell.stop,hv]
  | @next s hs b ih =>
    let c := current h s
    change ((c.child b).level = 0 ∨ potential v (c.child b :: s) + (c.child b).level ≤ h) ∧
      (h ≤ potential v (c.child b :: s) → (c.child b).level = 0 ∧ (c.child b).Contains v)
    rw [potential]
    rcases ih.1 with h₀|hl
    · have h₀' : c.level = 0 := h₀
      rw [show c.child b = c by simp [Cell.child,h₀']]
      refine ⟨Or.inl h₀', fun hp => ⟨h₀',?_⟩⟩
      by_cases hg : c.Contains v
      · exact hg
      rw [if_neg hg] at hp
      exact (ih.2 (by omega)).2
    change potential v s + c.level ≤ h at hl
    have hc : (c.child b).level = c.level - 1 := by
      unfold Cell.child
      split
      · omega
      rfl
    by_cases hz : c.level = 0
    · rw [show c.child b = c by simp [Cell.child,hz]]
      refine ⟨Or.inl hz, fun hp => ⟨hz,?_⟩⟩
      by_contra hn
      rw [if_neg hn] at hp
      omega
    split <;> constructor
    · right; omega
    · exact fun _ => ⟨by omega,‹_›⟩
    · right; omega
    · intro; omega

theorem Valid.recover (hs : Valid h s) (hv : v < 2^h) (hp : h ≤ potential v s) :
    (current h s).start = v := by
  obtain ⟨hl,ha,hb⟩ := (hs.invariant hv).2 hp
  rw [Cell.stop,hl,pow_zero] at hb
  omega

end IntervalSums.Comparison
