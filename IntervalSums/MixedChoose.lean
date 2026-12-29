/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing the decision sequence for every lifted word -/
namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive
noncomputable section

private theorem join_forest {S R A : Type} {Γ : Grammar S R A} {p q t u w v}
    (h : Derives Γ p t w) (g : Derives Γ q u v) : Derives Γ (p++q) (t++u) (w++v) := by
  induction h with
  | nil => simpa
  | letter a _ ih => exact .letter a ih
  | child r d _ _ it =>
    simp only [List.cons_append,List.append_assoc]
    exact .child r d it

variable {V G I : Type} {n B : ℕ} {X : Input V G I n} [Fintype I] [DecidableEq I]

def Follows (z : I → Bool) : Act X B → Prop
  | .inr (.inl ⟨p,k,y⟩) => y = z (p.offers.get k)
  | _ => True

def Can (y : X.Path) (z : I → Bool) (ps : List (Node X B ⊕ Letter G n B))
    (w : List (Letter G n B)) :=
  ∃ ts, Derives (grammar X B) ps ts w ∧ ∀ t ∈ ts, Preserves y t ∧ Follows z t

variable {y : X.Path} {z : I → Bool} {ps qs : List (Node X B ⊕ Letter G n B)}
    {w v : List (Letter G n B)}

theorem Can.nil : Can (B := B) y z [] [] := ⟨[],.nil,by simp⟩

theorem Can.letter (e : Letter G n B) : Can y z [.inr e] [e] := ⟨[],.letter _ .nil,by simp⟩

theorem Can.append (h : Can y z ps w) (g : Can y z qs v) :
    Can y z (ps++qs) (w++v) := by
  obtain ⟨ts,d,hd⟩ := h
  obtain ⟨us,e,he⟩ := g
  exact ⟨_,join_forest d e, fun t ht => (List.mem_append.mp ht).elim (hd t) (he t)⟩

theorem Can.apply (t : Act X B) (h : Can y z (parts t) w)
    (hp : Preserves y t) (hf : Follows z t) : Can y z [.inl (src t)] w := by
  obtain ⟨ts,d,hd⟩ := h
  have hh := Derives.child t d Derives.nil
  rw [List.append_nil,List.append_nil] at hh
  refine ⟨_,hh,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|e
  · exact ⟨hp,hf⟩
  · exact hd u e

theorem Can.scan (p : Pivot X B) (h : Can y z (parts (.inr (.inr p))) w)
    (k : Fin (p.offers.length + 1)) : Can y z [.inl (atScan p k)] w := by
  induction k using Fin.induction with
  | zero => exact Can.apply (.inr (.inr p)) h trivial trivial
  | succ k ih => exact Can.apply (.inr (.inl ⟨p,k,z (p.offers.get k)⟩)) ih trivial rfl

variable (ε : ℝ) (x : X.Expanded B) (z : I → Bool)

def withInitial (K : Block n) :=
  (if K = initial n then [X.letters ε x 0] else []) ++ word ε x K

theorem realize_branch (hn : 0 < n) (K : Block n) (hk : ClosedOK x K) :
    Can x.1 z (branch K) (withInitial ε x K) := by
  induction K using (measure (len (n := n))).wf.induction with
  | h K ih =>
    by_cases hl : 0 < len K
    · obtain ⟨p,rfl,hp⟩ := choose ε x hl hk
      have ha := ih p.before p.smaller.1 hp.left
      have hb := ih p.after p.smaller.2.1 hp.right
      have bound : len p.block ≤ n := by unfold len; omega
      have ea : p.before ≠ initial n := by
        intro he
        have h := p.smaller.1
        rw [he,show len (initial n) = n by simp [len,initial]] at h
        omega
      have eb : p.after ≠ initial n := by
        intro he
        have h := p.smaller.2.1
        rw [he,show len (initial n) = n by simp [len,initial]] at h
        omega
      rw [withInitial,if_neg ea,List.nil_append] at ha
      rw [withInitial,if_neg eb,List.nil_append] at hb
      have hw : Can x.1 z (parts (.inr (.inr p))) (word ε x p.block) := by
        rw [word_split ε x p hp.edge]
        exact (ha.append (Can.letter _)).append hb
      have hs := Can.scan p hw (Fin.last p.offers.length)
      rw [branch,if_pos hl]
      apply Can.apply (.inl (p,X.letters ε x 0)) _ (hp.preserves _) trivial
      simp only [parts,withInitial]
      split
      · exact (Can.letter _).append hs
      · exact hs
    · have he : K ≠ initial n := by
        intro h; subst K; simp [len,initial,hn] at hl
      rw [branch,if_neg hl,withInitial,if_neg he,word_empty ε x hl]
      exact Can.nil

theorem choose_path (hn : 0 < n) :
    ∃ ts, Accepted (grammar X B) ts (List.ofFn (X.letters ε x)) ∧
      ∀ t ∈ ts, Preserves x.1 t ∧ Follows z t := by
  have h := realize_branch ε x z hn (initial n) (by simp [ClosedOK,initial])
  have e : withInitial ε x (initial n) = List.ofFn (X.letters ε x) := by
    simp only [withInitial,if_true,word,initial,Fin.val_last,Fin.val_zero,Nat.zero_add]
    rw [List.take_of_length_le (by simp),List.ofFn_succ]
    rfl
  rw [branch,if_pos (show 0 < len (initial n) by simpa [len,initial] using hn),e] at h
  obtain ⟨ts,d,hd⟩ := h
  exact ⟨ts,⟨_,rfl,d⟩,hd⟩

end
end IntervalSums.MixedPivot
