/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchRoute
public import IntervalSums.RankArms
public import IntervalSums.ExpandedPositions

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending verification slots at an occupied rank node

At a fixed depth the source is the unique ancestor of the node.
Only its target can still vary. The three colors correspond to the
source itself, its left neighbor and its right neighbor. This argument
does not require distinct ranks at the physical cuts.
-/
namespace IntervalSums.Upper.NamedKey.DownSlots
open Classical Finset PatternRoles GridFit ExpandedPositions Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u j : ℕ} {X : RankData n H}

/-- A site on the part of a verification path inside its source.
The distance field is allowed to be any retained distance, so later
tests for the exact meeting only remove sites from this family. -/
@[ext] structure Visit (X : RankData n H) (m u j : ℕ) where
  k : Fin (Full.cap m)
  depth : ℕ
  source : ℕ
  target : ℕ
  node : j ∈ X.occupied u
  fit : depth ≤ m-k.val/2
  ancestor : source = j / 2^depth
  occupied : target ∈ X.occupied (u+depth)
  near : target = source ∨ target+1 = source ∨ source+1 = target

namespace Visit
variable (v : Visit X m u j)

theorem depth_le : v.depth ≤ m := v.fit.trans (Nat.sub_le _ _)

def level : Fin (m+1) := ⟨v.depth,Nat.lt_succ_of_le v.depth_le⟩

def color : Fin 3 :=
  if v.target = v.source then 0 else if v.target < v.source then 1 else 2

def route : Route m := ⟨v.k,.inr v.level⟩

theorem color_eq (w : Visit X m u j) (hd : v.depth = w.depth) (hc : v.color = w.color) :
    v.target = w.target := by
  have he : v.source = w.source := by rw [v.ancestor,w.ancestor,hd]
  have hv := v.near
  have hw := w.near
  unfold color at hc
  split_ifs at hc <;> omega

theorem route_inj (w : Visit X m u j) (hc : v.color = w.color) (hr : v.route = w.route) :
    v = w := by
  have hk : v.k = w.k := congrArg Sigma.fst hr
  have hl : some v.level = some w.level := congrArg Route.level hr
  have hd : v.depth = w.depth := congrArg Fin.val (Option.some.inj hl)
  exact Visit.ext hk hd (by rw [v.ancestor,w.ancestor,hd]) (v.color_eq w hd hc)

def slots (X : RankData n H) (m u j : ℕ) : Visit X m u j ↪ Fin 3 × Route m :=
  ⟨fun v => (v.color,v.route),fun v w he =>
    v.route_inj w (congrArg Prod.fst he) (congrArg Prod.snd he)⟩

instance : Fintype (Visit X m u j) :=
  Fintype.ofInjective _ (slots X m u j).injective

theorem multiplicity (d : Route m) :
    Fintype.card {v : Visit X m u j // v.route = d} ≤ 3 := by
  rw [← Fintype.card_fin 3]
  apply Fintype.card_le_of_injective (fun v => v.val.color)
  exact fun v w hc => Subtype.ext (v.val.route_inj w.val hc (v.property.trans w.property.symm))

theorem source_mem : v.source ∈ X.occupied (u+v.depth) := by
  rw [v.ancestor]
  exact X.ancestor_mem v.node v.depth

abbrev src := X.block (u+v.depth) v.source
abbrev dst := X.block (u+v.depth) v.target

theorem inside :
    v.src.lo ≤ (X.block u j).lo ∧ (X.block u j).hi ≤ v.src.hi :=
  X.block_nested v.node v.ancestor.symm

theorem reference :
    v.src.lo ≤ (X.block u j).lo ∧ (X.block u j).lo ≤ v.src.hi :=
  ⟨v.inside.1,(X.block u j).nonempty.trans v.inside.2⟩

theorem touch :
    v.src.hi+1 = v.dst.lo ∨ v.dst.hi+1 = v.src.lo ∨ v.src.lo = v.dst.lo := by
  unfold src dst
  have hs := v.source_mem
  have ht := v.occupied
  rcases v.near with he|he|he
  · rw [he]
    exact Or.inr (Or.inr rfl)
  · rw [← he] at hs ⊢
    exact Or.inr (Or.inl (X.touch ht hs))
  · rw [← he] at ht ⊢
    exact Or.inl (X.touch hs ht)

/-- Encode the relative height with the zero offset at twice the cap. -/
def touching : Touching n v.k (X.block u j).lo where
  height := ⟨2 * Full.cap m + v.depth,by have := v.depth_le; unfold Full.cap; omega⟩
  orientation := Fin.castLE (by decide : 3 ≤ 4) v.color
  source := v.src
  target := v.dst
  source_bound := X.block_hi _ _
  target_bound := X.block_hi _ _
  touch := v.touch
  inside := Or.inl ⟨v.reference.1,v.reference.2.trans (Nat.le_succ _)⟩

variable {L : ℕ} {B : Type} (turn : B → Fin (2^L)) (b : B)

def scope : Origin.Scope v.k :=
  Origin.route (h := u+v.depth) (e := u) turn b (by simpa using v.fit)

theorem scope_level : (v.scope turn b).level = Route.level v.route := by
  apply congrArg some
  apply Fin.ext
  exact Nat.add_sub_cancel_left _ _

theorem scope_keys : (v.scope turn b).K =
    MarkRoute.verificationSet turn (u+v.depth) (m-v.k.val/2) u b := rfl

theorem start (h : v.depth = 0) : (v.scope turn b).K = univ := by
  rw [scope_keys,h,Nat.add_zero,MarkRoute.verification_start]

theorem stop (h : v.depth = m-v.k.val/2) : (v.scope turn b).K = ∅ :=
  route_empty turn _ b (by omega)

/-- Going to the parent preserves the source and its neighbor. The
verification depth drops by one. At depth zero the full observation
is read at the source and no predecessor is needed here. -/
def parent (hv : 0 < v.depth) : Visit X m (u+1) (j/2) where
  k := v.k
  depth := v.depth-1
  source := v.source
  target := v.target
  node := by simpa using X.ancestor_mem v.node 1
  fit := (Nat.sub_le _ _).trans v.fit
  ancestor := by
    rw [v.ancestor,Nat.div_div_eq_div_mul,← Nat.pow_succ',show (v.depth-1).succ = v.depth by omega]
  occupied := by
    rw [show u+1+(v.depth-1) = u+v.depth by omega]
    exact v.occupied
  near := v.near

def fromChild (X : RankData n H) (m u j : ℕ) :
    {v : Visit X m u j // 0 < v.depth} ↪ Visit X m (u+1) (j/2) :=
  ⟨fun v => v.val.parent v.property,fun v w he => by
    have hc := congrArg Visit.color he
    have hk := congrArg Visit.k he
    have ht : v.val.depth-1 = w.val.depth-1 := congrArg Visit.depth he
    have hv := v.property
    have hw := w.property
    have hd : v.val.depth = w.val.depth := by omega
    exact Subtype.ext (Visit.ext hk hd (by rw [v.val.ancestor,w.val.ancestor,hd])
      (v.val.color_eq w.val hd hc))⟩

theorem same_blocks (hv : 0 < v.depth) :
    (v.parent hv).src = v.src ∧ (v.parent hv).dst = v.dst := by
  simp only [src,dst,parent,show u+1+(v.depth-1) = u+v.depth by omega,and_self]

theorem scope_subset (hv : 0 < v.depth) {x : B} {bit : Bool}
    (hb : turn b = Turns.descend (turn x) bit) :
    (v.scope turn b).K ⊆ ((v.parent hv).scope turn x).K := by
  simp only [scope_keys,parent,show u+1+(v.depth-1) = u+v.depth by omega]
  exact MarkRoute.verification_subset _ _ _ (by omega) hb

/-- At the actual rank index the parity of the index supplies the
correct turn. This also handles a unary transition to a right child. -/
theorem memory_subset (hv : 0 < v.depth) (L : ℕ) :
    (v.scope id (Turns.memory L j)).K ⊆
      ((v.parent hv).scope id (Turns.memory L (j/2))).K := by
  apply v.scope_subset id _ hv (bit := decide (j%2 = 1))
  simp only [id_eq,Turns.descend_eq]
  apply congrArg (Turns.memory L)
  by_cases he : j%2 = 1 <;> simp [he] <;> omega

end Visit
end
end IntervalSums.Upper.NamedKey.DownSlots

namespace IntervalSums.RankData
open Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.DownSlots
noncomputable section

variable {n H : ℕ} (X : RankData n H)

abbrev Down (m u j : ℕ) := Visit X m u j

def downSlots (m u j : ℕ) : X.Down m u j ↪ Fin 3 × Route m :=
  Visit.slots X m u j

theorem down_multiplicity (m u j : ℕ) (d : Route m) :
    Fintype.card {v : X.Down m u j // v.route = d} ≤ 3 := Visit.multiplicity d

/-- The layer numbers may also be used for upward rows because the
two types of rows occupy different summands of the route index. -/
def downPositions {e : ℕ} (m u j : ℕ) (c : Fin 3 ↪ Fin e) :
    X.Down m u j ↪ Fin e × Route m :=
  ⟨fun v => (c v.color,v.route),fun v w he => by
    have hr := congrArg Prod.snd he
    exact (X.downSlots m u j).injective (Prod.ext (c.injective (congrArg Prod.fst he)) hr)⟩

end
end IntervalSums.RankData
