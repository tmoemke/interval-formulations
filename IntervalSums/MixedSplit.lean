/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedCredit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Cutting at the first open position in a block
A closed child is processed one position at a time. This gives
capacity tests even in parts of a word where no letter opens.
-/
namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive
noncomputable section

variable {V G I : Type} {n B : ℕ} {X : Input V G I n} (ε : ℝ) (x : X.Expanded B)

def word (K : Block n) :=
  ((List.ofFn (X.letters ε x)).take (K.2.1.val+1)).drop (K.1.val+1)

theorem word_empty {K : Block n} (h : ¬0 < len K) : word ε x K = [] := by
  unfold len at h
  rw [word,List.drop_take,Nat.sub_eq_zero_of_le (by omega),List.take_zero]

theorem word_split (p : Pivot X B) (e : p.edge = X.letters ε x p.edge.1) :
    word ε x p.block = word ε x p.before ++ [p.edge] ++ word ε x p.after := by
  let l := List.ofFn (X.letters ε x)
  let a := p.block.1.val+1
  let b := p.block.2.1.val+1
  let j := p.edge.1.val
  have hp := p.inside
  change a ≤ j ∧ j ≤ p.block.2.1.val at hp
  have h : j < l.length := by simpa [l,j] using p.edge.1.isLt
  have eb : (l.take (j+1)).drop a = (l.take j).drop a ++ [p.edge] := by
    rw [List.take_succ_eq_append_getElem h,List.drop_append_of_le_length
      (by rw [List.length_take];omega)]
    congr 2
    exact (List.getElem_ofFn h).trans e.symm
  have ea : p.pos - 1 + 1 = j := by
    change j-1+1 = j
    unfold a at hp; omega
  unfold word
  simp only [Pivot.before,Pivot.after,ea]
  change (l.take b).drop a =
    (l.take j).drop a ++ [p.edge] ++ (l.take b).drop (j+1)
  rw [← eb]
  conv_lhs => rw [← List.take_append_drop (j+1) (l.take b),List.take_take,
    Nat.min_eq_left (show j+1 ≤ b by unfold b;omega),
    List.drop_append_of_le_length (by rw [List.length_take];omega)]

def ClosedOK (K : Block n) : Prop :=
  K.2.2 = true → ∀ j, (cell K).Has j → X.event x.1 j = false

theorem event_at (j : Fin (n+1)) :
    X.event x.1 j.val = X.opening (X.letters ε x j).2.1 := by
  rw [Input.event,dif_pos (Nat.le_of_lt_succ j.isLt)]
  rfl

structure First (p : Pivot X B) : Prop where
  edge : p.edge = X.letters ε x p.edge.1
  least : ∀ j, (cell p.block).Has j → X.event x.1 j = true →
    p.lit = true ∧ p.pos ≤ j

theorem choose {K : Block n} (hl : 0 < len K) (hk : ClosedOK x K) :
    ∃ p : Pivot X B, p.block = K ∧ First ε x p := by
  classical
  by_cases ho : ∃ j, (cell K).Has j ∧ X.event x.1 j = true
  · obtain ⟨hm,he⟩ := Nat.find_spec ho
    let j : Fin (n+1) := ⟨Nat.find ho,lt_of_le_of_lt hm.2 K.2.1.isLt⟩
    change X.event x.1 j.val = true at he
    rw [event_at ε x] at he
    have e : Possible X K (X.letters ε x j) := by
      refine ⟨hm,fun h => ?_,fun h => ?_⟩
      · exact (event_at ε x j).symm.trans (hk h _ hm)
      · exact False.elim (by rw [he] at h; contradiction)
    refine ⟨⟨(K,_),e⟩,rfl,rfl,fun i hi h => ⟨he,?_⟩⟩
    exact Nat.find_min' ho ⟨hi,h⟩
  · unfold len at hl
    let j : Fin (n+1) := ⟨K.1.val+1,by omega⟩
    have hm : (cell K).Has j.val := ⟨le_rfl,by dsimp [cell,j];omega⟩
    have he : X.opening (X.letters ε x j).2.1 = false := by
      rw [← event_at ε x]
      exact Bool.eq_false_iff.mpr (fun h => ho ⟨_,hm,h⟩)
    have e : Possible X K (X.letters ε x j) := ⟨hm,fun _ => he,fun _ => rfl⟩
    exact ⟨⟨(K,_),e⟩,rfl,rfl,fun i hi h => (ho ⟨i,hi,h⟩).elim⟩

variable {ε x} {p : Pivot X B}

theorem First.left (h : First ε x p) : ClosedOK x p.before := by
  intro _ j hj
  apply Bool.eq_false_iff.mpr
  intro he
  have hi := p.inside
  have hh : (cell p.block).Has j := by
    simp only [Cell.Has,cell,Pivot.before] at *
    omega
  have := (h.least j hh he).2
  simp only [Cell.Has,cell,Pivot.before] at *
  omega

theorem First.right (h : First ε x p) : ClosedOK x p.after := by
  intro hl j hj
  apply Bool.eq_false_iff.mpr
  intro he
  have hi := p.inside
  have hh : (cell p.block).Has j := by
    simp only [Cell.Has,cell,Pivot.after,Pivot.pos] at *
    omega
  have := (h.least j hh he).1
  simp [Pivot.after,this] at hl

theorem First.preserves [Fintype I] [DecidableEq I] (h : First ε x p) (e : Letter G n B) :
    Preserves x.1 (.inl (p,e)) := by
  intro i hi
  obtain ⟨j,ha,hb,hj⟩ := (X.hits_iff x.1 i).mp hi
  have he : X.event x.1 j.val = true := by
    rw [Input.event,dif_pos (Nat.le_of_lt_succ j.isLt)]; exact hj
  unfold available
  split
  next hK =>
    have hm : (cell p.block).Has j.val := ⟨by dsimp [cell];omega,hb.trans hK.2.2⟩
    obtain ⟨hl,hle⟩ := h.least _ hm he
    by_cases hpos : X.a i < p.pos
    · have hmem : i ∈ p.offers := (p.mem i).mpr
        ⟨hl,⟨hpos,hle.trans hb⟩,⟨Nat.succ_le_succ hK.2.1,hK.2.2⟩⟩
      exact (List.count_pos_iff.mpr hmem).trans_le (Nat.le_add_right _ _)
    · rw [if_pos (show p.after.2.2 = false ∧ p.after.1.val ≤ X.a i ∧ X.b i ≤ p.after.2.1.val
        from ⟨by simp [Pivot.after,hl],Nat.le_of_not_gt hpos,hK.2.2⟩)]
      exact Nat.le_add_left _ _
  · exact Nat.zero_le _

end
end IntervalSums.MixedPivot
