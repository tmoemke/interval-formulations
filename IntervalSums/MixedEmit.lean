/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedChoose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The common letter certifies the service decision and the reported value -/
namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive Service CutPaths
noncomputable section

variable {V G I : Type} {n B : ℕ} {X : Input V G I n} [Fintype I]

private theorem in_word {ps ts ws} (h : Derives (grammar X B) ps ts ws)
    {e : Letter G n B} (he : Sum.inr e ∈ ps) : e ∈ ws := by
  induction h with
  | nil => cases he
  | letter a _ ih => simpa using (List.mem_cons.mp he).imp Sum.inr.inj ih
  | child _ _ _ _ it => exact List.mem_append.mpr (.inr (it (by simpa using he)))

/-- Every scan must eventually emit its reserved arc. -/
theorem reserved {ps ts ws} (h : Derives (grammar X B) ps ts ws) (p : Pivot X B) :
    (∀ k, Sum.inl (atScan p k) ∈ ps → p.edge ∈ ws) ∧
    (∀ k y, Sum.inr (Sum.inl ⟨p,k,y⟩) ∈ ts → p.edge ∈ ws) := by
  induction h with
  | nil => simp
  | letter a _ ih =>
    refine ⟨fun k hk => List.mem_cons_of_mem _ (ih.1 k ?_),
      fun k y h => List.mem_cons_of_mem _ (ih.2 k y h)⟩
    simpa using hk
  | child t d _ ih it =>
    constructor
    · intro k hk
      rcases List.mem_cons.mp hk with hsrc|ht
      · apply List.mem_append.mpr
        left
        rcases t with ⟨p',e⟩|⟨p',k',y⟩|p'
        · cases hsrc
        · change Sum.inl (atScan p k) = Sum.inl (atScan p' k'.succ) at hsrc
          cases hsrc
          exact ih.1 _ (List.mem_singleton_self _)
        · change Sum.inl (atScan p k) = Sum.inl (atScan p' 0) at hsrc
          cases hsrc
          exact in_word d (by simp [grammar,parts])
      · exact List.mem_append.mpr (.inr (it.1 k ht))
    · intro k y hk
      rcases List.mem_cons.mp hk with rfl|ht
      · exact List.mem_append.mpr (.inl (ih.1 k.castSucc (List.mem_singleton_self _)))
      · exact List.mem_append.mpr ((List.mem_append.mp ht).imp (ih.2 k y) (it.2 k y))

variable [DecidableEq I]

def ticket (i : I) : Act X B → Option (Letter G n B)
  | .inr (.inl ⟨p,k,y⟩) => if p.offers.get k = i ∧ y = true then some p.edge else none
  | _ => none

def given (i : I) (t : Act X B) : ℝ := bit (ticket i t).isSome

def estimate (ε : ℝ) (T : Tables Unit I) (i : I) (t : Act X B) : ℝ :=
  match ticket i t with
  | none => 0
  | some e => X.report ε T i e

def chosen (ts : List (Act X B)) (i : I) := !(ts.filterMap (ticket i)).isEmpty

theorem length_le (ts : List (Act X B)) (i : I) :
    (ts.filterMap (ticket i)).length ≤ (ts.map (visit i)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    simp only [ticket] at ih
    rcases t with ⟨p,e⟩|⟨p,k,y⟩|p <;> simp only [ticket,visit]
    · exact ih.trans (Nat.le_add_left _ _)
    · by_cases he : p.offers.get k = i
      · cases y <;> simp only [he, true_and, Bool.false_eq_true, if_true, if_false, List.length_cons] <;> omega
      · simpa only [he,false_and,if_false,zero_add] using ih
    · exact ih.trans (Nat.le_add_left _ _)

theorem chosen_eq {ts ws} (h : Accepted (grammar X B) ts ws) {z : I → Bool}
    {y : X.Path} (hl : X.Lit y z) (hp : ∀ t ∈ ts, Preserves y t ∧ Follows z t) :
    chosen ts = z := by
  funext i
  have eq : (ts.filterMap (ticket i)).length =
      if z i then (ts.map (visit i)).sum else 0 := by
    have hf : ∀ t ∈ ts, Follows z t := fun t h => (hp t h).2
    clear hp h
    induction ts with
    | nil => simp
    | cons t ts ih =>
      specialize ih (fun u hu => hf u (List.mem_cons_of_mem _ hu))
      specialize hf t List.mem_cons_self
      rw [List.filterMap_cons,List.map_cons,List.sum_cons]
      rcases t with ⟨p,e⟩|⟨p,k,v⟩|p <;> simp only [ticket,visit,Follows] at *
      · simpa using ih
      · by_cases he : p.offers.get k = i
        · rw [he] at hf
          cases hz : z i <;> rw [hz] at ih hf <;> simp only [he,hf,true_and, Bool.false_eq_true, if_true, if_false, List.length_cons, Nat.add_comm] at * <;> omega
        · simpa only [he,false_and,if_false,zero_add] using ih
      · simpa using ih
  cases hi : z i with
  | false =>
    rw [if_neg (by simp [hi])] at eq
    unfold chosen; rw [List.length_eq_zero_iff.mp eq]; rfl
  | true =>
    have hv := visited h (fun t ht => (hp t ht).1) i (hl i hi)
    rw [if_pos hi] at eq
    unfold chosen
    cases e : ts.filterMap (ticket i) with
    | nil => rw [e,List.length_nil] at eq; omega
    | cons => rfl

theorem given_sum (ts : List (Act X B)) (i : I) :
    (ts.map (given i)).sum = (ts.filterMap (ticket i)).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,ih]
    unfold given
    cases ticket i t <;> simp [bit,add_comm]

theorem estimate_sum (ε : ℝ) (T : Tables Unit I) (ts : List (Act X B)) (i : I) :
    (ts.map (estimate ε T i)).sum =
      ((ts.filterMap (ticket i)).map (X.report ε T i)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,ih]
    unfold estimate
    cases ticket i t <;> simp

end
end IntervalSums.MixedPivot
