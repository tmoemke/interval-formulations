/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedCommon
public import IntervalSums.AdaptiveCapBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# First-open pivots and binary admission decisions

An active block (a,b] opens its first open position j, leaving a closed
left child and an active right child. If no position opens, j = a+1
and the right child is closed as well. In a closed block the only
transitions have the latter form. Thus we still test capacities at every
closed position, even if it is in none of the newly admitted intervals.
-/

namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive Adaptive.Cap
noncomputable section

abbrev Block (n : ℕ) := Fin (n+1) × Fin (n+1) × Bool

variable {V G I : Type} {n B : ℕ} (X : Input V G I n)

def cell (K : Block n) : Cell := ⟨K.1.val+1,K.2.1.val⟩
def len (K : Block n) := K.2.1.val - K.1.val
def initial (n : ℕ) : Block n := (0,Fin.last n,false)

def interval (i : I) : Cell := ⟨X.a i + 1,X.b i⟩

def Possible (K : Block n) (e : Letter G n B) : Prop :=
  (cell K).Has e.1.val ∧ (K.2.2 = true → X.opening e.2.1 = false) ∧
  (X.opening e.2.1 = false → e.1.val = K.1.val+1)

abbrev Pivot (B : ℕ) := {u : Block n × Letter G n B // Possible X u.1 u.2}

namespace Pivot
variable {X}
abbrev block (p : Pivot X B) := p.val.1
abbrev edge (p : Pivot X B) := p.val.2
abbrev pos (p : Pivot X B) := p.edge.1.val
abbrev lit (p : Pivot X B) := X.opening p.edge.2.1

/-- Strict left block (a,j-1]. -/
def before (p : Pivot X B) : Block n :=
  (p.block.1,⟨p.pos-1,by have := p.edge.1.isLt; unfold pos; omega⟩,true)

def after (p : Pivot X B) : Block n :=
  (p.edge.1,p.block.2.1,!p.lit)

theorem inside (p : Pivot X B) : (cell p.block).Has p.pos := p.property.1

def Eligible (p : Pivot X B) (i : I) : Prop :=
  p.lit = true ∧ (interval X i).Has p.pos ∧ (interval X i).Sub (cell p.block)

variable [Fintype I]

def offers (p : Pivot X B) : List I := by
  classical
  exact (Finset.univ : Finset I).toList.filter (fun i => decide (p.Eligible i))

theorem mem (p : Pivot X B) (i : I) : i ∈ p.offers ↔ p.Eligible i := by
  classical
  simp [offers]

theorem nodup (p : Pivot X B) : p.offers.Nodup := by
  classical
  exact (Finset.nodup_toList _).filter _

theorem count (p : Pivot X B) : p.offers.length ≤ Fintype.card I := by
  classical
  exact (List.length_filter_le _ _).trans (by simp)

theorem atIndex (p : Pivot X B) (k : Fin p.offers.length) : p.Eligible (p.offers.get k) :=
  (p.mem _).mp (List.get_mem ..)

end Pivot

variable [Fintype I]

abbrev Scan (B : ℕ) := Σ p : Pivot X B, Fin p.offers.length × Bool
abbrev Node (B : ℕ) := Block n ⊕ (Σ p : Pivot X B, Fin (p.offers.length + 1))
abbrev Act (B : ℕ) := (Pivot X B × Letter G n B) ⊕ Scan X B ⊕ Pivot X B

variable {X}

abbrev beginAt (K : Block n) : Node X B := .inl K
abbrev atScan (p : Pivot X B) (k : Fin (p.offers.length+1)) : Node X B := .inr ⟨p,k⟩

def slot : Node X B → Cell
  | .inl K => cell K
  | .inr a => cell a.1.block

def phase : Node X B → Option ℕ
  | .inl _ => none
  | .inr a => some a.1.pos

def cmd : Act X B → Cmd
  | .inl (p,_) => .start p.pos
  | .inr (.inl ⟨p,k,y⟩) => .add p.pos (interval X (p.offers.get k)) y.toNat
  | .inr (.inr p) => .finish p.pos

def src : Act X B → Node X B
  | .inl (p,_) => beginAt p.block
  | .inr (.inl ⟨p,k,_⟩) => atScan p k.succ
  | .inr (.inr p) => atScan p 0

def branch (K : Block n) : List (Node X B ⊕ Letter G n B) :=
  if 0 < len K then [.inl (beginAt K)] else []

def parts : Act X B → List (Node X B ⊕ Letter G n B)
  | .inl (p,e) => (if p.block = initial n then [.inr e] else []) ++
      [.inl (atScan p (Fin.last p.offers.length))]
  | .inr (.inl ⟨p,k,_⟩) => [.inl (atScan p k.castSucc)]
  | .inr (.inr p) => branch p.before ++ [.inr p.edge] ++ branch p.after

def height : Node X B → ℕ
  | .inl K => len K * (Fintype.card I + 2) + (Fintype.card I + 1)
  | .inr ⟨p,k⟩ => len p.block * (Fintype.card I + 2) + k.val

theorem branch_mem {K : Block n} {s : Node X B} :
    Sum.inl s ∈ branch (X := X) (B := B) K ↔ 0 < len K ∧ s = beginAt K := by
  unfold branch
  split <;> simp_all

omit [Fintype I] in
theorem Pivot.smaller (p : Pivot X B) :
    len p.before < len p.block ∧ len p.after < len p.block ∧
    len p.before + 1 + len p.after = len p.block := by
  have h := p.inside
  simp only [len,before,after,cell,Cell.Has,pos] at *
  omega

theorem start_mem {p : Pivot X B} {e : Letter G n B} {s : Node X B} :
    Sum.inl s ∈ parts (.inl (p,e)) ↔ s = atScan p (Fin.last p.offers.length) := by
  simp only [parts]
  split <;> simp

theorem end_mem {p : Pivot X B} {s : Node X B} :
    Sum.inl s ∈ parts (.inr (.inr p)) ↔
      (0 < len p.before ∧ s = beginAt p.before) ∨ (0 < len p.after ∧ s = beginAt p.after) := by
  simp [parts,branch_mem]

private theorem shorter {p : Pivot X B} {K : Block n} (h : len K < len p.block) :
    height (beginAt (X := X) (B := B) K) < height (atScan p 0) := by
  have h' := Nat.mul_le_mul_right (Fintype.card I + 2)
    (show len K + 1 ≤ len p.block from h)
  rw [Nat.add_mul,one_mul] at h'
  simp only [height,Fin.val_zero]
  omega

theorem down (t : Act X B) (s : Node X B) (h : .inl s ∈ parts t) :
    height s < height (src t) := by
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · obtain rfl := start_mem.mp h
    simpa [height,src,beginAt,atScan] using Nat.lt_succ_of_le p.count
  · simp only [parts,List.mem_singleton,Sum.inl.injEq] at h
    subst s
    simp [height,src,atScan]
  · rcases end_mem.mp h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact shorter p.smaller.1
    · exact shorter p.smaller.2.1

def grammar (X : Input V G I n) (B : ℕ) : Grammar (Node X B) (Act X B) (Letter G n B) where
  src := src
  parts := parts
  root s := s = beginAt (initial n)
  height := height
  down := down

theorem arity (t : Act X B) : ((grammar X B).parts t).length ≤ 3 := by
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · simp only [grammar,parts]; split <;> simp
  · simp [grammar,parts]
  · simp only [grammar,parts,branch]; split <;> split <;> simp

theorem child (t : Act X B) (s : Node X B) (h : .inl s ∈ parts t) :
    (cmd t).Child (slot (src t)) (slot s) (phase s) := by
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · obtain rfl := start_mem.mp h
    exact ⟨rfl,rfl⟩
  · simp only [parts,List.mem_singleton,Sum.inl.injEq] at h
    subst s
    exact ⟨rfl,rfl⟩
  · have hin := p.inside
    rcases end_mem.mp h with ⟨_,rfl⟩|⟨_,rfl⟩
    all_goals
      refine ⟨rfl,fun z hz => ?_⟩
      simp only [slot,beginAt,src,atScan,cell,Pivot.before,Pivot.after,Pivot.pos,
        Cell.Has,Batch.Towards,decide_eq_true_eq] at *
      split <;> omega

theorem owned_append (f : Node X B → Cell) (ps qs : List (Node X B ⊕ Letter G n B))
    (z : ℕ) : owned f (ps ++ qs) z = owned f ps z + owned f qs z := by
  induction ps with
  | nil => simp [owned]
  | cons p ps ih => cases p <;> simp [owned,ih,add_assoc]

theorem owned_branch (K : Block n) (z : ℕ) :
    owned (slot (X := X) (B := B)) (branch K) z = atK (cell K) z := by
  unfold branch
  split
  · simp [owned,slot]
  · simp only [owned,atK,cell,Cell.Has,len] at *
    split <;> omega

theorem cover (t : Act X B) (z : ℕ) :
    owned slot (parts t) z + (cmd t).done z = atK (slot (src t)) z := by
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · simp only [parts]; split <;> simp [owned,slot,src,cmd,Cmd.done,beginAt,atScan]
  · simp [parts,owned,slot,src,cmd,Cmd.done,atScan]
  · have h := p.inside
    simp only [parts,owned_append,owned_branch,owned,cmd,Cmd.done,slot,src,atScan,atK,
      Cell.Has,cell,Pivot.before,Pivot.after,Pivot.pos] at *
    split_ifs <;> omega

def layout (X : Input V G I n) (B : ℕ) : Layout (grammar X B) n where
  slot := slot
  phase := phase
  op := cmd
  root s h := by change s = beginAt _ at h; subst s; exact ⟨rfl,rfl⟩
  sub s := by
    rcases s with K|⟨p,k⟩
    · exact ⟨Nat.succ_pos _,Nat.le_of_lt_succ K.2.1.isLt⟩
    · exact ⟨Nat.succ_pos _,Nat.le_of_lt_succ p.block.2.1.isLt⟩
  form t := by
    rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
    · exact ⟨rfl,p.inside⟩
    · exact ⟨rfl,(p.atIndex k).2⟩
    · exact ⟨rfl,p.inside⟩
  child := child
  cover := cover

end
end IntervalSums.MixedPivot
