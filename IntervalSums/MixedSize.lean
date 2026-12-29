/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Explicit size bound on the joint grammar -/
namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive Adaptive.Cap CutPaths Finset
noncomputable section
open Classical
set_option synthInstance.maxSize 512

variable {V G I : Type} {n : ℕ} (X : Input V G I n)
    [Fintype I] [Fintype G] (B : ℕ)

def blocks (n : ℕ) := (n+1)*((n+1)*2)
def letters (g n B : ℕ) := (n+1)*(g*((n+1)*2^B)^2)
def vertices (v n B : ℕ) := (n+2)*(v*((n+1)*2^B)*2)
def nodes (g m n B : ℕ) := blocks n + blocks n*letters g n B*(m+1)
def actions (g m n B : ℕ) := blocks n*letters g n B*letters g n B +
    (blocks n*letters g n B*(m*2) + blocks n*letters g n B)

omit [Fintype I] [Fintype G] in
theorem blocks_eq : Fintype.card (Block n) = blocks n := by simp [Block,blocks]

omit [Fintype I] in
theorem pivots_le :
    Fintype.card (Pivot X B) ≤ blocks n * letters (Fintype.card G) n B := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  rw [Fintype.card_prod,blocks_eq,card_letter]
  exact le_rfl

theorem nodes_le :
    Fintype.card (Node X B) ≤ nodes (Fintype.card G) (Fintype.card I) n B := by
  rw [nodes,Fintype.card_sum,blocks_eq,Fintype.card_sigma]
  apply Nat.add_le_add_left
  apply (sum_le_sum (s := (univ : Finset (Pivot X B))) (g := fun _ => Fintype.card I + 1)
    (fun p _ => by rw [Fintype.card_fin]; exact Nat.succ_le_succ p.count)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (pivots_le X B)

theorem actions_le :
    Fintype.card (Act X B) ≤ actions (Fintype.card G) (Fintype.card I) n B := by
  rw [actions,Fintype.card_sum,Fintype.card_prod,card_letter,Fintype.card_sum,Fintype.card_sigma]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (pivots_le X B))
    (Nat.add_le_add ?_ (pivots_le X B))
  apply (sum_le_sum (s := (univ : Finset (Pivot X B))) (g := fun _ => Fintype.card I * 2)
    (fun p _ => by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
                   exact Nat.mul_le_mul_right 2 p.count)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (pivots_le X B)

variable [Fintype V] (P : Config n) (ε : ℝ) (T : Tables Unit I) (q : ℕ)

abbrev FullState := State (Node X B × Store P) (Vert V n B)

abbrev FullRule := JointRule X (selector B X P ε T) ε T q

theorem states_le :
    Fintype.card (FullState X B P) ≤
      nodes (Fintype.card G) (Fintype.card I) n B * 2^bits P *
        vertices (Fintype.card V) n B ^ 2 := by
  rw [card_states,card_vert]
  exact Nat.mul_le_mul_right _ ((Layout.state_count P).trans
    (Nat.mul_le_mul_right _ (nodes_le X B)))

theorem rules_le :
    Fintype.card (FullRule X B P ε T q) ≤
      actions (Fintype.card G) (Fintype.card I) n B * 2^bits P *
      vertices (Fintype.card V) n B *
      max (vertices (Fintype.card V) n B) (letters (Fintype.card G) n B) ^ 3 := by
  cases isEmpty_or_nonempty (Vert V n B) with
  | inl h =>
    letI : IsEmpty (FullRule X B P ε T q) := ⟨fun t => h.false t.2.1⟩
    rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  | inr h =>
    have ho : OutdegreeLE (X.reports B q ε T) (Fintype.card (Letter G n B)) :=
      fun _ s _ => Finset.card_le_univ s
    have hc : ∀ t, ((layout X B).expand P |>.parts t).length ≤ 3 := by
      intro t
      simp only [Layout.expand,List.length_map]
      exact arity _
    apply (rule_card ho hc).trans
    rw [card_vert,card_letter]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (((layout X B).rule_count P).trans
      (Nat.mul_le_mul_right _ (actions_le X B))))

omit [Fintype V] [Fintype G] in
theorem steps_le {ts ws}
    (h : Accepted (joint X (selector B X P ε T) ε T q) ts ws) :
    ts.length ≤ n+n+Fintype.card I := by
  have ha := (project h).1
  have hb := ((layout X B).sound P ha).1
  simpa only [List.length_map] using num_rules hb

end
end IntervalSums.MixedPivot
