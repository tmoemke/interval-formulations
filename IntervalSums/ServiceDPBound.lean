/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceDPInput
public import IntervalSums.ServiceDPMarks
public import IntervalSums.MixedOriginal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of every subtree, including unreachable ones

The dynamic program can consider states that never occur in a complete
derivation. Their witnesses still use at most two rules per position and
one scan per request. No preprocessing to prune the grammar is needed.
-/
namespace IntervalSums.ServiceDP
open MixedService MixedPivot CutCommonWord Adaptive.Cap CutPaths
noncomputable section

variable {V G I : Type} {n B : ℕ} {X : Input V G I n}
    [Fintype I] [DecidableEq I] {P : Config n} {ε : ℝ} {T : Tables Unit I}
    {D : Listing ((layout X B).expand P)} {q : ℕ} {μ : I → ℝ}

theorem credit_bound (s : Node X B) (i : I) : credit i s ≤ 1 := by
  have ha (K : Block n) : available X i K ≤ 1 := by unfold available;split <;> omega
  rcases s with K|⟨p,k⟩
  · exact ha K
  · have he := congrArg (List.count i) (List.take_append_drop k.val p.offers)
    rw [List.count_append] at he
    change (p.offers.take k.val).count i + available X i p.after ≤ 1
    have := (credit_le p i).trans (ha p.block)
    omega

omit [DecidableEq I] in
theorem fee_bound (s : Node X B) : unfinished s ≤ n+n := by
  have ha (K : Block n) : len K ≤ n := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ K.2.1.isLt)
  rcases s with K|⟨p,k⟩
  · exact Nat.add_le_add (ha K) (ha K)
  · exact (Nat.sub_le _ _).trans (Nat.add_le_add (ha p.block) (ha p.block))

theorem subtree {s : Node X B} {ts ws} (hd : Derives (grammar X B) [.inl s] ts ws) :
    ts.length ≤ n+n+Fintype.card I := by
  have hc (i : I) : (ts.map (visit i)).sum ≤ 1 := by
    refine le_trans (upper hd (credit i) (visit i) ?_) ?_
    · rintro (⟨p,e⟩|⟨p,k,y⟩|p)
      · change 0 + MixedPivot.mass (credit i) (parts (.inl (p,e))) ≤ available X i p.block
        rw [zero_add,credit_start]; exact credit_le p i
      · exact (credit_scan p k y i).le
      · exact (credit_end p i).le
    · simpa only [MixedPivot.mass,List.map_singleton,List.sum_singleton,Sum.elim_inl] using credit_bound s i
  have hf : (ts.map fee).sum ≤ n+n := by
    refine le_trans (upper hd unfinished fee ?_) ?_
    · rintro (⟨p,e⟩|⟨p,k,y⟩|p)
      · have := p.smaller
        simp only [grammar,parts]; split <;>
          simp [fee,src,beginAt,atScan,MixedPivot.mass,unfinished] <;> omega
      · simp [grammar,parts,src,atScan,fee,MixedPivot.mass,unfinished]
      · have := p.smaller
        simp only [grammar,parts,mass_append,unfinished_branch]
        simp [fee,MixedPivot.mass,src,unfinished,atScan]
        omega
    · simpa only [MixedPivot.mass,List.map_singleton,List.sum_singleton,Sum.elim_inl] using fee_bound s
  have he (l : List (Act X B)) :
      l.length = (l.map fee).sum + ∑ i, (l.map (visit i)).sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.length_cons,ih]
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
      rcases t with ⟨p,e⟩|⟨p,k,y⟩|p <;> simp [fee,visit] <;> omega
  rw [he]
  refine Nat.add_le_add hf ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)

theorem short_trees :
    ShortTrees (short_gram B X P ε T D q) (n+n+Fintype.card I) := by
  intro s ts ws hd
  have h := (layout X B).project P (D.project (project_derivation hd))
  simpa only [List.length_map] using subtree (s := s.1.val.1) h

omit [DecidableEq I] in
theorem arity_bound (t : Act X B) : (children (parts t)).length ≤ 2 := by
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · simp only [parts]; split <;> simp [children]
  · simp [parts,children]
  · simp only [parts,MixedPivot.branch]; split <;> split <;> simp [children]

theorem short_binary : Binary (short_gram B X P ε T D q) := by
  intro t
  have he := arity_bound t.1.val.val.1
  rw [← originalParts t] at he
  suffices hh : ∀ ps, (children (ps.map (originalPart D q ε T))).length =
      (children ps).length by rwa [← hh]
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.map_cons, children,originalPart, Function.comp_apply,
      forget,Listing.erase,Layout.forget,List.length_cons] at * <;> omega

theorem marks_correct (t : ShortRule B X P ε T D q) (d : Exact G I n) :
    weight d (outputs t.1.val.val.1) = (short_out B X P ε T D q μ).exact d t := by
  rcases d with c|i
  · rw [outputs_coord]
    change _ = output D.grammar (X.reports B q ε T) 0 (X.readArc c) t
    rw [original_output,Pi.zero_apply,zero_add]
  · rw [outputs_served]
    change _ = output D.grammar (X.reports B q ε T) ((short B X P ε T D).served i) 0 t
    rw [original_output]
    have hz (ps : List (Node X B ⊕ Letter G n B)) :
        fees (0 : Letter G n B → ℝ) ps = 0 := by
      induction ps with
      | nil => rfl
      | cons a _ ih => cases a <;> simp [fees] at * <;> assumption
    rw [hz,add_zero]
    rfl

end
end IntervalSums.ServiceDP
