/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Marks
public import IntervalSums.Grid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local verification of a packet of marks

All requests in a packet concern one candidate block. An index is
checked at the current split or routed to exactly one child. The value
to check can be a cell, a probe answer or any function of the position.
Only the values at the designated indices are used.
-/
namespace IntervalSums.Route
open Marks Finset

variable {B : Type} (z : ℕ → ℕ) (read : ℕ → ℕ → B) (claim : ℕ → B)

def inside (s : Finset ℕ) (a w : ℕ) :=
  s.filter (fun i => a < z i ∧ z i < a+w)

/-- Local rule on the three boundary cases at an internal node. -/
def stop (s : Finset ℕ) (a w l j u : ℕ) :=
  ∀ i ∈ s, (z i ≤ a → claim i = read i l) ∧
    (z i = a+w → claim i = read i j) ∧
    (a+2*w ≤ z i → claim i = read i u)

def packet : Tree → ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
  | .node j L R, d+1, h+1, l, u, a, s =>
    stop z read claim s a (2^h) l j u ∧
    packet L d h l j a (inside z s a (2^h)) ∧
    packet R d h j u (a+2^h) (inside z s (a+2^h) (2^h))
  | T,d,h,l,u,a,s => ∀ i ∈ s, claim i = read i (T.locate d h l u a (z i))

variable (T : Tree) (d h l u a : ℕ) (s : Finset ℕ)

theorem packet_iff :
    packet z read claim T d h l u a s ↔
      ∀ i ∈ s, claim i = read i (T.locate d h l u a (z i)) := by
  induction T generalizing d h l u a s with
  | gap | leaf => simp [packet]
  | node j L R il ir =>
    cases d with
    | zero => simp [packet]
    | succ d =>
      cases h with
      | zero => simp [packet]
      | succ h =>
        rw [packet,il,ir]
        simp only [stop,inside,mem_filter,Tree.locate,pow_succ]
        have hw : 0 < 2^h := Nat.two_pow_pos _
        constructor
        · rintro ⟨hb,hl,hr⟩ i hi
          obtain ⟨h₁,h₂,h₃⟩ := hb i hi
          split_ifs with h1 h2 h3 h4
          · exact h₁ h1
          · exact h₃ (by omega)
          · exact h₂ h3
          · exact hl i ⟨hi,by omega⟩
          · exact hr i ⟨hi,by omega⟩
        · intro hc
          refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
          · specialize hc i hi
            split_ifs at hc <;> exact ⟨by intros; first | assumption | omega,
              by intros; first | assumption | omega, by intros; first | assumption | omega⟩
          · specialize hc i hi.1
            split_ifs at hc <;> first | assumption | omega
          · specialize hc i hi.1
            split_ifs at hc <;> first | assumption | omega

theorem restrict {v : ℕ → B} (he : ∀ i ∈ s, claim i = v i) :
    packet z read claim T d h l u a s ↔ packet z read v T d h l u a s := by
  rw [packet_iff,packet_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]

/-- Every checked message is determined on its index set. -/
theorem valid {r : ℕ → ℕ} (ht : Tree.Valid r T h l u a)
    (hz : ∀ i ∈ s, 2^(h-d) ∣ z i - a) :
    packet z read claim T d h l u a s ↔ ∀ i ∈ s, claim i = read i (boundary r l (z i) u) := by
  rw [packet_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [ht.locate_eq (hz i hi)]

theorem nested (a w b v : ℕ) (hl : a ≤ b) (hu : b+v ≤ a+w) :
    inside z (inside z s a w) b v = inside z s b v := by
  ext i
  simp only [inside,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,by omega⟩,h.2⟩

theorem shift (b : ℕ) :
    inside (fun i => b+z i) s (b+a) h = inside z s a h := by
  ext i
  simp [inside,add_assoc]

theorem pending (C : Block) (q w : ℕ) :
    inside (C.threshold q) (range (q+1)) a w = C.pending q a w := rfl

theorem empty_of_outside (C : Block) {q w : ℕ} (hq : 0 < q)
    (ho : a+w ≤ C.origin ∨ C.origin+C.width ≤ a) : C.pending q a w = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  have he := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc : ceilDiv (i*C.width) q ≤ C.width :=
    (ceilDiv_le_iff hq).mpr (Nat.mul_le_mul_right _ he)
  unfold Block.threshold at hl hu
  omega

/-- Shifting every rank and threshold by the same amount changes no
verification. Thus the meeting can always start at relative origin 0. -/
theorem locate_shift (b c : ℕ) :
    T.locate d h l u (b+a) (b+c) = T.locate d h l u a c := by
  induction T generalizing a l u d h with
  | gap => rfl
  | leaf => simp [Tree.locate]
  | node j L R il ir =>
    cases d <;> cases h <;> simp [Tree.locate,add_assoc,il,ir]

theorem packet_shift (b : ℕ) :
    packet (fun i => b+z i) read claim T d h l u (b+a) s ↔ packet z read claim T d h l u a s := by
  simp only [packet_iff,locate_shift]

/-- A grid can be conveyed by the length exponent and one bit relative
to the first position of a descendant. -/
noncomputable def recover (e : ℕ) (atChild : ℝ) (prev : Bool) :=
  let g := (2:ℝ)^e
  ((⌊atChild / g⌋₊ - (if prev then 1 else 0) : ℕ) : ℝ) * g

theorem header (start finish v : ℝ) (hs : 0 ≤ start) (ha : start ≤ v) (hb : v ≤ finish) :
    let e := Grid.exponent (finish-start)
    ∃ b, recover e v b = Grid.origin (2^e) start := by
  intro e
  have hw : v - start ≤ (2:ℝ)^e :=
    (sub_le_sub_right hb start).trans
      (Grid.span_le_width _)
  rcases Grid.relative_origin hs ha hw (by positivity) with h|h
  · exact ⟨false,by simp [recover,Grid.origin,h]⟩
  · exact ⟨true,by simp [recover,Grid.origin,h]⟩

end IntervalSums.Route
