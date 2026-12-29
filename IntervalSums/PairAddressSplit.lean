/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairAddress
public import IntervalSums.PairWire
public import IntervalSums.PatternRolesRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical address lists on the ports of a genuine split

The physical endpoints and height in a state determine the interval
and the depth. Once a target height, an address group and the truthful
code have been fixed, the law on a state can be computed without the
other two ports of the tuple.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.PairAddress
open Classical Flow Flow.System Layout Draw Decorated
noncomputable section

set_option synthInstance.maxSize 2048

variable {n H d : ℕ} {A S J D X B : Type} {P : Instance n A S J D}
    {Y : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

/-- The two child intervals meet at the exclusive upper cut of the first. -/
structure Split (s a b : Ordinary.State n H d S) : Prop where
  left : a.lo = s.lo
  right : b.hi = s.hi
  mid : a.hi.val + 1 = b.lo.val
  lower : s.lo.val ≤ b.lo.val
  upper : b.lo.val ≤ s.hi.val + 1
  down₁ : s.level.val = a.level.val + 1
  down₂ : s.level.val = b.level.val + 1

variable {w : Tuple P Y δ H d W} {s a b : State n H d S B}
    {x : Flow.Tree (Tuple P Y δ H d W)}

private theorem split_of_below (hk : kids w = .split a b)
    (ha : PatternRoles.Schedule.Below a (src w))
    (hb : PatternRoles.Schedule.Below b (src w)) : Split (src w).1 a.1 b.1 := by
  obtain ⟨⟨⟨⟨u,m,k⟩,hr⟩,f,p,r⟩,hx⟩ := w
  change Ordinary.Rule _ _ _ u m k at hr
  change Extra W u m k f p r at hx
  change pair p r k = .split a b at hk
  change PatternRoles.Schedule.Below a (u,f) at ha
  change PatternRoles.Schedule.Below b (u,f) at hb
  change Split u a.1 b.1
  cases hr with
  | stop | step | left | right => cases hk
  | split i e v z h h' l r j j' =>
    cases hx
    cases hk
    have hl := (hb (by simp)).2.2.1
    have hu := (ha (by simp)).2.2.2
    have he : v.hi.val + 1 = z.lo.val := by rw [j,j']; rfl
    exact ⟨l,r,he,hl,he ▸ Nat.succ_le_succ hu,h,by simp [h,h']⟩

/-- Occupancy gives the endpoint inequalities even though the local
ordinary rule in isolation does not test the widths of its children. -/
theorem split_of_valid [DecidableEq (Tuple P Y δ H d W)]
    (hx : (grammar P Y δ H d W).Valid s x) (hw : 0 < x.count w)
    (hk : kids w = .split a b) : Split (src w).1 a.1 b.1 := by
  letI : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
  have ht : TurnRead.Carries W (fun _ => Turns.memory 0 0) :=
    ⟨fun _ _ => rfl, fun _ => ⟨fun _ _ => Subsingleton.elim ..,fun _ _ => Subsingleton.elim ..⟩⟩
  apply split_of_below hk
  · exact (PatternRoles.Schedule.occupied ht hx hw
      (show (kids w).Has a by rw [hk]; exact Or.inl rfl)).1
  · exact (PatternRoles.Schedule.occupied ht hx hw
      (show (kids w).Has b by rw [hk]; exact Or.inr rfl)).1

variable (R : PairAddress P X) [Fintype D]
    {F I C : Type} {m q t l : ℕ}

def localLaw (u : Ordinary.State n H d S) :=
  R.law u.lo.val (u.hi.val+1)

def names (u b : Ordinary.State n H d S) :=
  R.μ u.lo.val b.lo.val (u.hi.val+1)

def children (u b : Ordinary.State n H d S) :=
  R.v u.lo.val b.lo.val (u.hi.val+1)

variable {u v z : Ordinary.State n H d S}

theorem names_normal (e : Split u v z) : (R.names u z).Normal :=
  R.μ_normal _ _ _ e.lower e.upper

theorem children_normal (u z : Ordinary.State n H d S) (j : Bool) :
    (R.children u z j).Normal := R.v_normal ..

theorem left_law (e : Split u v z) : R.children u z false = R.localLaw v := by
  change R.law u.lo.val z.lo.val = R.law v.lo.val (v.hi.val+1)
  rw [e.left,e.mid]

theorem right_law (e : Split u v z) : R.children u z true = R.localLaw z := by
  change R.law z.lo.val (u.hi.val+1) = R.law z.lo.val (z.hi.val+1)
  rw [e.right]

theorem parent_law (e : Split u v z) (f : X → ℝ) :
    ((R.names u z).bind (R.children u z)).avg f = (R.localLaw u).avg f :=
  R.bind_avg _ _ _ e.lower e.upper f

def listAt (f : F) (code : X → PairMarked X q l) (k : ℕ) (u : Ordinary.State n H d S) :
    Law (Wire F X m q l) :=
  if hk : k ≤ m then
    if k = 0 then Law.pure (f,none)
    else Wire.listLaw f hk (R.localLaw u) code
  else Law.pure (f,none)

/-- The target height and the current state determine the depth.
A start carries just the verification data. -/
def wire (h : ℕ) (tag : State n H d S B → F) (code : X → PairMarked X q l)
    (s : State n H d S B) : Law (Wire F X m q l) :=
  R.listAt (tag s) code (h - s.1.level.val) s.1

theorem wire_normal (h : ℕ) (tag : State n H d S B → F) (code : X → PairMarked X q l)
    (s : State n H d S B) : (R.wire h tag code s (m := m)).Normal := by
  unfold wire listAt
  split_ifs
  · simp [Law.Normal]
  · exact Law.iid_normal _ (show ((R.localLaw s.1).map code).Normal from R.law_normal _ _)
  · simp [Law.Normal]

def incident (u a b : Ordinary.State n H d S) : Port → Ordinary.State n H d S
  | .source => u
  | .left => a
  | .right => b

variable [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (e : Split u v z) (f : Port → F) (ht : t+1 ≤ m)
    (o : (I ⊕ C) ≃ Fin (slots q t l)) (code : X → PairMarked X q l)

include e in
theorem report (i : Port) (g : Wire F X m q l → ℝ) :
    ((Wire.store f ht o).report (R.names u z) (R.children u z) code i).avg g =
      (R.listAt (f i) code (u.level.val+t - (incident u v z i).level.val)
        (incident u v z i) (m := m)).avg g := by
  cases i with
  | source =>
    simp only [incident,Nat.add_sub_cancel_left,listAt,dif_pos (Nat.le_of_succ_le ht)]
    by_cases h : t = 0
    · rw [if_pos h,Law.pure_avg]
      exact Wire.start f ht o _ _ code h (R.names_normal e) (R.children_normal u z) g
    rw [if_neg h,Wire.incoming f ht o _ _ code h (R.names_normal e) (R.children_normal u z)]
    exact R.bind_iid _ _ _ e.lower e.upper code
      (fun y => g (Wire.send (f .source) (Nat.le_of_succ_le ht) y))
  | left =>
    have he : u.level.val+t-v.level.val = t+1 := by have := e.down₁; omega
    simp only [incident,he,listAt,dif_pos ht, Nat.succ_ne_zero, if_false]
    rw [← R.left_law e]
    rfl
  | right =>
    have he : u.level.val+t-z.level.val = t+1 := by have := e.down₂; omega
    simp only [incident,he,listAt,dif_pos ht, Nat.succ_ne_zero, if_false]
    rw [← R.right_law e]
    rfl

end
end IntervalSums.Upper.NamedKey.GridFit.PairAddress
