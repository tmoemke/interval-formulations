/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedEmit
public import IntervalSums.AdaptiveCapCount

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The two-sided selection theorem -/
namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive Adaptive.Cap Service CutPaths
noncomputable section

variable {V G I : Type} {n B : ℕ} {X : Input V G I n} [Fintype I] [DecidableEq I]
    {ts : List (Act X B)} {ws : List (Letter G n B)} {i : I} {e : Letter G n B}

theorem evidence (h : Accepted (grammar X B) ts ws)
    (ht : e ∈ ts.filterMap (ticket i)) :
    e ∈ ws ∧ X.a i < e.1.val ∧ e.1.val ≤ X.b i ∧ X.opening e.2.1 = true := by
  obtain ⟨_,_,hd⟩ := h
  obtain ⟨t,hm,he⟩ := List.mem_filterMap.mp ht
  rcases t with ⟨p,f⟩|⟨p,k,y⟩|p <;> simp only [ticket] at he
  · contradiction
  · split at he
    next hi =>
      have h := p.atIndex k
      rw [hi.1] at h
      cases he
      exact ⟨(reserved hd p).2 _ _ hm,h.2.1.1,h.2.1.2,h.1⟩
    · contradiction
  · contradiction

theorem given_bit (h : Accepted (grammar X B) ts ws) (i : I) :
    (ts.map (given i)).sum = bit (chosen ts i) := by
  rw [given_sum,chosen]
  have hlen := (length_le ts i).trans (visit_le h i)
  cases he : ts.filterMap (ticket i) with
  | nil => simp [bit]
  | cons a l =>
    rw [he] at hlen
    have hl : l = [] := by simpa using hlen
    simp [hl,bit]

theorem unit_load (t : Act X B) (j : ℕ) :
    ((cmd t).weight j : ℝ) =
    ∑ i, if X.a i < j ∧ j ≤ X.b i then given i t else 0 := by
  rcases t with ⟨p,f⟩|⟨p,k,y⟩|p
  · simp [cmd,Cmd.weight,given,ticket,bit]
  · rw [Finset.sum_eq_single (p.offers.get k)]
    · cases y <;> simp [cmd,Cmd.weight,interval,Cell.Has,given,ticket,bit]
    · intro i _ hi
      simp only [given,ticket,hi.symm,false_and,if_false]
      simp [bit]
    · simp
  · simp [cmd,Cmd.weight,given,ticket,bit]

theorem load_eq (h : Accepted (grammar X B) ts ws) (j : ℕ) :
    ((layout X B).load ts j : ℝ) = load X.a X.b (chosen ts) j := by
  unfold load
  simp only [← given_bit h]
  clear h
  induction ts with
  | nil => simp [Layout.load]
  | cons t ts ih =>
    rw [Layout.load_cons,Nat.cast_add,ih]
    change ((cmd t).weight j : ℝ) + _ = _
    rw [unit_load,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp

variable (X) (B) (P : Config n) (ε : ℝ) (T : Tables Unit I)

def selector :
    Selector (Node X B × Store P) ((layout X B).Rule P) G I n B where
  gram := (layout X B).expand P
  served i := given i ∘ (layout X B).erase P
  estimate i := estimate ε T i ∘ (layout X B).erase P


variable {X B P ε T}

theorem emit (T : Tables Unit I) {us : List ((layout X B).Rule P)} {x : X.Expanded B}
    (hd : Accepted (grammar X B) (us.map ((layout X B).erase P))
      (List.ofFn (X.letters ε x))) :
    Emission X (selector B X P ε T) ε T us x (chosen (us.map ((layout X B).erase P))) := by
  intro i
  simp only [selector,← List.map_map]
  refine ⟨given_bit hd i,?_⟩
  generalize he : us.map ((layout X B).erase P) = ts at *
  have hlen := (length_le ts i).trans (visit_le hd i)
  rw [estimate_sum]
  unfold chosen
  cases h : ts.filterMap (ticket i) with
  | nil => simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false,List.map_nil,List.sum_nil]
  | cons e l =>
    rw [h] at hlen
    have hl : l = [] := by simpa using hlen
    subst l
    obtain ⟨hm,ha,hb,ho⟩ := evidence (e := e) (i := i) hd (by rw [h]; exact List.mem_cons_self)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
    simp only [List.isEmpty_cons,Bool.not_false,if_true,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    exact ⟨j,ha,hb,ho,rfl⟩

theorem selects (hn : 0 < n) (hu : P.u = X.u) :
    Selects X (selector B X P ε T) ε T (P.C*P.h) := by
  constructor
  · intro us x h
    obtain ⟨hd,hf⟩ := (layout X B).sound P h
    refine ⟨_,?_,emit T hd⟩
    intro j h1 h2
    rw [← load_eq hd,← hu]
    exact_mod_cast (show (layout X B).load _ j ≤ P.u j by simpa using hf j h1 h2)
  · intro x z h
    obtain ⟨ts,d,hp⟩ := choose_path ε x z hn
    have hz := chosen_eq d h.1 hp
    have safe : (layout X B).Safe P (P.C*P.h) ts := by
      intro j h1 h2
      have hh := h.2.1 j h1 h2
      rw [← hz,← load_eq d] at hh
      have hcap := h.2.2 j h1 h2
      have hl : (layout X B).load ts j ≤ X.u j - P.C*P.h := by exact_mod_cast hh
      rw [hu]
      omega
    obtain ⟨us,hd,he⟩ := (layout X B).complete P d safe
    refine ⟨us,hd,?_⟩
    change chosen ts = z at hz
    rw [← hz,← he]
    exact emit T (by rwa [he])

end
end IntervalSums.MixedPivot
