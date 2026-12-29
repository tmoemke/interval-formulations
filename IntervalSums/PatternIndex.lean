/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Full

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Indexing correction patterns at a meeting

In a nontrivial meeting the three ordered block indices straddle a
dyadic split. Both anchors are within one block of the central cut,
so its block is one of the two touching the split. Three bits record
the side of the central block and whether each anchor differs from it.
Together with the correction type this uses 24 of the 96 available
slots. Occupancy checks can discard additional patterns.
-/

namespace IntervalSums.PatternIndex

/-- Block indices at distance `k` from their least common ancestor. -/
structure Valid (k a j b : ℕ) : Prop where
  left : a ≤ j
  right : j ≤ b
  nearLeft : j ≤ a + 1
  nearRight : b ≤ j + 1
  joined : Shift.Joined a j b k
  first : k = 0 ∨ ¬ Shift.Joined a j b (k - 1)

theorem Valid.of_meeting {a j b t : ℕ} (hl : a ≤ j) (hr : j ≤ b)
    (hnl : j ≤ a + 1) (hnr : b ≤ j + 1) (root : Shift.Joined a j b t) :
    Valid (Shift.meeting a j b t) a j b := by
  obtain ⟨_, hj, hmin⟩ := Shift.meeting_spec root
  refine ⟨hl, hr, hnl, hnr, hj, ?_⟩
  by_cases he : Shift.meeting a j b t = 0
  · exact Or.inl he
  · exact Or.inr (hmin _ (by omega))

/-- The first block in the right half of the ancestor with index `u`.
At distance zero the convention is to place the split after the block. -/
def splitAt (k u : ℕ) : ℕ := u * 2 ^ k + 2 ^ (k - 1)

theorem Valid.central {k a j b : ℕ} (h : Valid k a j b) :
    j ≤ splitAt k (j / 2^k) ∧ splitAt k (j / 2^k) ≤ j + 1 := by
  cases k with
  | zero => simp [splitAt]
  | succ k =>
    let u := j / 2 ^ (k + 1)
    let w := 2 ^ k
    have low : u * 2 ^ (k + 1) ≤ a := by
      unfold u
      rw [← h.joined.1]
      exact Nat.div_mul_le_self _ _
    have high : b < u * 2 ^ (k + 1) + 2 ^ (k + 1) := by
      unfold u
      rw [h.joined.2]
      exact (Full.origin_bounds _ _).2
    have hne : ¬Shift.Joined a j b k := h.first.resolve_left (by omega)
    have hw : u * 2 ^ (k + 1) = u * w * 2 := by rw [pow_succ, ← Nat.mul_assoc]
    rw [hw] at low
    rw [hw, pow_succ] at high
    change b < u * w * 2 + w * 2 at high
    have hu : (u * 2) * w = u * w * 2 := by rw [Nat.mul_right_comm]
    have left (x : ℕ) (hlo : u * w * 2 ≤ x) (hhi : x < u * w * 2 + w) :
        x / w = u * 2 := Nat.div_eq_of_lt_le (by rw [hu]; omega) (by rw [Nat.succ_mul, hu]; omega)
    have right (x : ℕ) (hlo : u * w * 2 + w ≤ x) (hhi : x < u * w * 2 + w * 2) :
        x / w = u * 2 + 1 := Nat.div_eq_of_lt_le
      (by rw [Nat.succ_mul, hu]; omega) (by rw [Nat.succ_mul, Nat.succ_mul, hu]; omega)
    have haj := h.left
    have hjb := h.right
    have hja := h.nearLeft
    have hbj := h.nearRight
    change ¬(a / w = j / w ∧ j / w = b / w) at hne
    have ha : a < u * w * 2 + w := by
      by_contra hn
      apply hne
      rw [right a (by omega) (by omega), right j (by omega) (by omega),
        right b (by omega) high]
      exact ⟨rfl,rfl⟩
    have hb : u * w * 2 + w ≤ b := by
      by_contra hn
      apply hne
      rw [left a low (by omega), left j (by omega) (by omega), left b (by omega) (by omega)]
      exact ⟨rfl,rfl⟩
    change j ≤ u * 2 ^ (k + 1) + w ∧ u * 2 ^ (k + 1) + w ≤ j + 1
    rw [hw]
    omega

private def kind : Part → ℕ
  | .left => 0
  | .right => 1
  | .joint => 2

def side (k j : ℕ) : ℕ := if j < splitAt k (j / 2^k) then 0 else 1

private theorem side_le (k j : ℕ) : side k j ≤ 1 := by unfold side; split <;> decide

private theorem kind_le (p : Part) : kind p ≤ 2 := by cases p <;> decide

/-- Assign a slot without needing any proof arguments. On a valid triple
the truncations by one have no effect. -/
def code (k a j b : ℕ) (p : Part) : Fin 96 :=
  ⟨side k j + 2 * min 1 (j - a) + 4 * min 1 (b - j) + 8 * kind p,
    by have := side_le k j; have := kind_le p; omega⟩

theorem code_lt (k a j b : ℕ) (p : Part) : (code k a j b p).val < 24 := by
  simp only [code]
  have := side_le k j
  have := kind_le p
  omega

/-- Recover the four fields using only distance, ancestor and slot index. -/
def decode (k u : ℕ) (c : Fin 96) : ℕ × ℕ × ℕ × Part :=
  let j := splitAt k u - 1 + c.val % 2
  let p := if c.val / 8 = 0 then Part.left else if c.val / 8 = 1 then Part.right else Part.joint
  (j - (c.val / 2) % 2, j, j + (c.val / 4) % 2, p)

theorem decode_code {k a j b : ℕ} (h : Valid k a j b) (p : Part) :
    decode k (j / 2^k) (code k a j b p) = (a, j, b, p) := by
  obtain ⟨h₁, h₂⟩ := h.central
  have hp : 0 < splitAt k (j / 2 ^ k) := by unfold splitAt; positivity
  have he : splitAt k (j / 2 ^ k) - 1 + side k j = j := by unfold side; split <;> omega
  obtain ⟨hl, hr, hnl, hnr, _, _⟩ := h
  have hs := side_le k j
  have hk := kind_le p
  let z := (code k a j b p).val
  have hz : z = side k j + 2 * (j-a) + 4 * (b-j) + 8 * kind p := by
    unfold z
    simp only [code]
    omega
  have h0 : z % 2 = side k j := by omega
  have h1 : (z / 2) % 2 = j-a := by omega
  have h2 : (z / 4) % 2 = b-j := by omega
  have h3 : z / 8 = kind p := by omega
  unfold decode
  dsimp only
  rw [h0, h1, h2, h3, he, Nat.sub_sub_self hl, Nat.add_sub_of_le hr]
  cases p <;> rfl

/-- At fixed meeting distance and ancestor, equal codes identify all
three blocks and the correction. -/
theorem code_injective {k a j b a' j' b' : ℕ} {p p' : Part}
    (h : Valid k a j b) (h' : Valid k a' j' b')
    (hu : j / 2^k = j' / 2^k) (hc : code k a j b p = code k a' j' b' p') :
    a = a' ∧ j = j' ∧ b = b' ∧ p = p' := by
  have he := decode_code h p
  rw [hu, hc, decode_code h' p'] at he
  simpa only [Prod.mk.injEq] using he.symm

end IntervalSums.PatternIndex
