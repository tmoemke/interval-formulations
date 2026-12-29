/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedPivot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Single offers and the linear bound on the number of rules

A request starts with one unit of credit. At an opening it either
remains in the right block or moves to the pending scan. The two
cases are disjoint. A scan consumes its credit irrevocably.
-/

namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive
noncomputable section

section
variable {S R A : Type} {Γ : Grammar S R A} {ps : List (S ⊕ A)} {ts : List R} {ws : List A}

def mass (f : S → ℕ) (ps : List (S ⊕ A)) :=
  (ps.map (Sum.elim f (fun _ => 0))).sum

theorem upper (h : Derives Γ ps ts ws) (f : S → ℕ) (fee : R → ℕ)
    (hl : ∀ t, fee t + mass f (Γ.parts t) ≤ f (Γ.src t)) :
    (ts.map fee).sum ≤ mass f ps := by
  induction h with
  | nil => simp [mass]
  | letter _ _ ih => simpa [mass] using ih
  | child t _ _ ih it =>
    have ht := hl t
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    rw [show ∀ s ps, mass f (Sum.inl s :: ps : List (S ⊕ A)) = f s + mass f ps from
      fun _ _ => rfl]
    omega

theorem lower (h : Derives Γ ps ts ws) (f : S → ℕ) (fee : R → ℕ)
    (hl : ∀ t ∈ ts, f (Γ.src t) ≤ fee t + mass f (Γ.parts t)) :
    mass f ps ≤ (ts.map fee).sum := by
  induction h with
  | nil => simp [mass]
  | letter _ _ ih => simpa [mass] using ih hl
  | child t _ _ ih it =>
    have ht := hl t (by simp)
    specialize ih fun u hu => hl u (by simp [hu])
    specialize it fun u hu => hl u (by simp [hu])
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    rw [show ∀ s ps, mass f (Sum.inl s :: ps : List (S ⊕ A)) = f s + mass f ps from
      fun _ _ => rfl]
    omega

theorem mass_append (f : S → ℕ) (ps qs : List (S ⊕ A)) :
    mass f (ps ++ qs) = mass f ps + mass f qs := by simp [mass]

end

variable {V G I : Type} {n B : ℕ} (X : Input V G I n)

/-- An unoffered request can only be in a block declared active. -/
def available (i : I) (K : Block n) :=
  if K.2.2 = false ∧ K.1.val ≤ X.a i ∧ X.b i ≤ K.2.1.val then 1 else 0

variable {X} [Fintype I] [DecidableEq I]

def credit (i : I) : Node X B → ℕ
  | .inl K => available X i K
  | .inr ⟨p,k⟩ => (p.offers.take k.val).count i + available X i p.after

def visit (i : I) : Act X B → ℕ
  | .inr (.inl ⟨p,k,_⟩) => if p.offers.get k = i then 1 else 0
  | _ => 0

theorem credit_root (i : I) :
    credit i (beginAt (X := X) (B := B) (initial n)) = 1 := by
  have hb := X.hbn i
  simp [credit,available,initial,hb]

theorem credit_start (p : Pivot X B) (e : Letter G n B) (i : I) :
    mass (credit i) (parts (.inl (p,e))) = p.offers.count i + available X i p.after := by
  simp only [parts]
  split <;> simp [mass,atScan,credit]

theorem credit_le (p : Pivot X B) (i : I) :
    p.offers.count i + available X i p.after ≤ available X i p.block := by
  have h := p.inside
  have hcl : p.block.2.2 = true → p.lit = false := p.property.2.1
  have he := (List.count_pos_iff (a := i) (l := p.offers)).trans (p.mem i)
  have hc := List.nodup_iff_count_le_one.mp p.nodup i
  simp only [available,Pivot.Eligible,Pivot.after,interval,cell,Cell.Has,Cell.Sub,Pivot.pos
    ] at *
  split_ifs <;> cases hl : p.lit <;> cases hb : p.block.2.2 <;>
    simp only [hl,hb,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,true_implies,implies_true,iff_false,true_and,false_and,not_false_eq_true] at * <;> omega

theorem credit_scan (p : Pivot X B) (k : Fin p.offers.length) (y : Bool) (i : I) :
    let t : Act X B := .inr (.inl ⟨p,k,y⟩)
    visit i t + mass (credit i) (parts t) = credit i (src t) := by
  simp only [visit,parts,src,mass,credit,atScan,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Sum.elim_inl,add_zero,Fin.val_succ,Fin.val_castSucc,
    List.take_succ_eq_append_getElem k.isLt,List.count_append,List.count_singleton,
    beq_iff_eq,List.get_eq_getElem]
  omega

theorem credit_branch (K : Block n) (i : I) :
    mass (credit (X := X) (B := B) i) (branch K) = available X i K := by
  have hh := X.hab i
  simp only [branch]
  split
  · simp [mass,credit,beginAt]
  · simp only [mass,List.map_nil,List.sum_nil,available,len] at *
    split <;> omega

theorem credit_end (p : Pivot X B) (i : I) :
    let t : Act X B := .inr (.inr p)
    visit i t + mass (credit i) (parts t) = credit i (src t) := by
  simp only [parts,mass_append,credit_branch]
  simp [mass,visit,src,atScan,credit,available,Pivot.before]

theorem visit_le {ts ws} (h : Accepted (grammar X B) ts ws) (i : I) :
    (ts.map (visit i)).sum ≤ 1 := by
  obtain ⟨s,hs,hd⟩ := h
  change s = beginAt _ at hs
  subst s
  rw [← credit_root (X := X) (B := B) i, ← add_zero (credit i _)]
  refine upper hd (credit i) (visit i) ?_
  rintro (⟨p,e⟩|⟨p,k,y⟩|p)
  · change 0 + mass (credit i) (parts (.inl (p,e))) ≤ available X i p.block
    rw [zero_add,credit_start]
    exact credit_le p i
  · exact (credit_scan p k y i).le
  · exact (credit_end p i).le

/-- A start is consistent with the chosen binary word if every hit
still available in the block moves either to the scan or to the right. -/
def Preserves (y : X.Path) : Act X B → Prop
  | .inl (p,_) => ∀ i, 0 < X.hits y i →
      available X i p.block ≤ p.offers.count i + available X i p.after
  | _ => True

theorem visited {ts ws} (h : Accepted (grammar X B) ts ws)
    {y : X.Path} (hp : ∀ t ∈ ts, Preserves y t) (i : I) (hi : 0 < X.hits y i) :
    1 ≤ (ts.map (visit i)).sum := by
  obtain ⟨s,hs,hd⟩ := h
  change s = beginAt _ at hs
  subst s
  rw [← credit_root (X := X) (B := B) i, ← add_zero (credit i _)]
  refine lower hd (credit i) (visit i) ?_
  rintro (⟨p,e⟩|⟨p,k,v⟩|p) ht
  · change available X i p.block ≤ 0 + mass (credit i) (parts (.inl (p,e)))
    rw [zero_add,credit_start]
    exact hp _ ht i hi
  · exact (credit_scan p k v i).symm.le
  · exact (credit_end p i).symm.le



def unfinished : Node X B → ℕ
  | .inl K => len K + len K
  | .inr ⟨p,_⟩ => len p.block + len p.block - 1

def fee : Act X B → ℕ
  | .inr (.inl _) => 0
  | _ => 1

omit [DecidableEq I] in
theorem unfinished_branch (K : Block n) :
    mass (unfinished (X := X) (B := B)) (branch K) = len K + len K := by
  unfold branch
  split
  · simp [mass,unfinished,beginAt]
  · simp [mass]; omega

omit [DecidableEq I] in
theorem fee_le {ts ws} (h : Accepted (grammar X B) ts ws) :
    (ts.map fee).sum ≤ n+n := by
  obtain ⟨s,hs,d⟩ := h
  change s = beginAt _ at hs
  subst s
  suffices (ts.map fee).sum ≤ mass unfinished
      ([.inl (beginAt (initial n))] : List (Node X B ⊕ Letter G n B)) by
    simpa [mass,unfinished,initial,beginAt,len] using this
  refine upper d unfinished fee ?_
  rintro (⟨p,e⟩|⟨p,k,y⟩|p)
  · have := p.smaller
    simp only [grammar,parts]; split <;>
      simp [fee,src,beginAt,atScan,mass,unfinished] <;> omega
  · simp [grammar,parts,src,atScan,fee,mass,unfinished]
  · have := p.smaller
    simp only [grammar,parts,mass_append,unfinished_branch]
    simp [fee,mass,src,unfinished,atScan]
    omega

theorem num_rules {ts ws} (h : Accepted (grammar X B) ts ws) :
    ts.length ≤ n+n+Fintype.card I := by
  have he (ts : List (Act X B)) :
      ts.length = (ts.map fee).sum + ∑ i, (ts.map (visit i)).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.length_cons,ih]
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
      rcases t with ⟨p,e⟩|⟨p,k,y⟩|p <;> simp [fee,visit] <;> omega
  rw [he]
  refine Nat.add_le_add (fee_le h) ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => visit_le h i)

end
end IntervalSums.MixedPivot
