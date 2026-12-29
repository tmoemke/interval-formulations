/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridPhysical
public import IntervalSums.PathReading
public import IntervalSums.PatternRolesWatchPoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Propagation on the two arms of a verification path

Each edge advances the relative step by one, retaining the ordered
pair of physical blocks. The two labels at a meeting share that pair
and the direction of the source. Their full observations therefore
have the same point and policy, even when encoded at different slots.
-/
namespace IntervalSums.RankData
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x u' x' P L : ℕ} {C C' : Cuts} {Ω I B : Type}
    {X X' : RankData n H}

namespace Arm
variable (a : X.Arm m u x)

/-- Go one step up either arm. The target parameters need only agree
propositionally with the ones computed at the child. -/
def up (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (ht : a.t < a.k.val) : X'.Arm m u' x' where
  h := a.h
  i := a.i
  k := a.k
  t := a.t+1
  right := a.right
  sourceRight := a.sourceRight
  left_mem := hX.symm ▸ a.left_mem
  right_mem := hX.symm ▸ a.right_mem
  height := by rw [← Nat.add_assoc,a.height,hu]
  within := ht
  separate := a.separate
  meet := a.meet
  node := by
    rw [hx,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    refine Eq.trans ?_ (congrArg (· / 2) a.node)
    split <;> rfl

/-- At the meeting the same verification goes back on the opposite arm. -/
def other (he : a.t = a.k.val) : X.Arm m u x :=
  { a with
    right := !a.right
    node := by
      obtain ⟨hl,hr⟩ := a.meeting_node he
      rw [hl,hr,ite_self] }

/-- Invariants identifying the directed physical crossing, independent
of the arm and step currently in use. -/
structure Same (b : X'.Arm m u' x') : Prop where
  ranks : X = X'
  height : a.h = b.h
  left : a.i = b.i
  distance : a.k = b.k
  direction : a.sourceRight = b.sourceRight

theorem same_up (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (ht : a.t < a.k.val) : a.Same (a.up hX hu hx ht) :=
  ⟨hX.symm,rfl,rfl,rfl,rfl⟩

theorem same_other (he : a.t = a.k.val) : a.Same (a.other he) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem other_twice (he : a.t = a.k.val) : (a.other he).other he = a :=
  Arm.ext rfl rfl rfl rfl (Bool.not_not _) rfl

theorem scope_full : a.scope.K = Finset.univ := rfl

variable {a} {b : X'.Arm m u' x'} (h : a.Same b)

include h in
theorem Same.symm : b.Same a :=
  ⟨h.ranks.symm,h.height.symm,h.left.symm,h.distance.symm,h.direction.symm⟩

include h in
theorem Same.level :
    Cuts.levelAt u (Route.source a.route) = Cuts.levelAt u' (Route.source b.route) :=
  (Cuts.arm_level a).trans (h.height.trans (Cuts.arm_level b).symm)

include h in
theorem Same.blocks (ok : C.Correct X m u x) (ok' : C'.Correct X' m u' x') :
    (Cuts.pathBlock Cuts.colors ok (.inl a)).source =
      (Cuts.pathBlock Cuts.colors ok' (.inl b)).source ∧
    (Cuts.pathBlock Cuts.colors ok (.inl a)).target =
      (Cuts.pathBlock Cuts.colors ok' (.inl b)).target := by
  change (if a.sourceRight then X.block a.h (a.i+1) else X.block a.h a.i) =
      (if b.sourceRight then X'.block b.h (b.i+1) else X'.block b.h b.i) ∧
    (if a.sourceRight then X.block a.h a.i else X.block a.h (a.i+1)) =
      (if b.sourceRight then X'.block b.h b.i else X'.block b.h (b.i+1))
  rw [h.height,h.left,h.direction,h.ranks]
  exact ⟨rfl,rfl⟩

end Arm

namespace Cuts

/-- Uniform slot operations do not inspect the index, ranks or current
sample. Up and back are mutually inverse on a traversed edge. -/
def upSlot (z : Fin 16 × Route m) : Fin 16 × Route m :=
  (z.1,⟨z.2.1,match z.2.2 with
    | .inl t => .inl ⟨min (t.val+1) z.2.1.val,by omega⟩
    | .inr t => .inr t⟩)

def backSlot (z : Fin 16 × Route m) : Fin 16 × Route m :=
  (z.1,⟨z.2.1,match z.2.2 with
    | .inl t => .inl ⟨t.val-1,by omega⟩
    | .inr t => .inr t⟩)

def otherSlot (z : Fin 16 × Route m) : Fin 16 × Route m :=
  let c := Arm.colors.symm ⟨z.1.val % 4,Nat.mod_lt _ (by decide)⟩
  (colors (Arm.colors (!c.1,c.2)),z.2)

variable (a : X.Arm m u x)

theorem arm_up_slot (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (ht : a.t < a.k.val) :
    upSlot (Paths.slot colors (.inl a)) = Paths.slot colors (.inl (a.up hX hu hx ht)) := by
  change (colors a.slot.1,(⟨a.k,.inl ⟨min (a.t+1) a.k.val,by omega⟩⟩ : Route m)) =
    (colors a.slot.1,(⟨a.k,.inl ⟨a.t+1,by omega⟩⟩ : Route m))
  simp only [min_eq_left (show a.t+1 ≤ a.k.val from ht)]

theorem arm_back_slot (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (ht : a.t < a.k.val) :
    backSlot (Paths.slot colors (.inl (a.up hX hu hx ht))) =
      Paths.slot colors (.inl a) := rfl

theorem arm_other_slot (he : a.t = a.k.val) :
    otherSlot (Paths.slot colors (.inl a)) = Paths.slot colors (.inl (a.other he)) := by
  let c := Arm.colors (a.right,a.sourceRight)
  let d := Arm.colors.symm ⟨c.val % 4,Nat.mod_lt _ (by decide)⟩
  change (colors (Arm.colors (!d.1,d.2)),a.route) =
    (colors (Arm.colors (!a.right,a.sourceRight)),a.route)
  have hd : d = (a.right,a.sourceRight) := by
    unfold d
    rw [show (⟨c.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = c from
      Fin.ext (Nat.mod_eq_of_lt c.isLt)]
    exact Arm.colors.symm_apply_apply _
  rw [hd]

theorem arm_parent (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (a : r.X.Arm m u r.x) (ht : a.t < a.k.val) :
    ∃ b : r'.X.Arm m u' r'.x, a.Same b ∧ b.right = a.right ∧ b.t = a.t+1 ∧
      upSlot (Paths.slot colors (.inl a)) = Paths.slot colors (.inl b) ∧
      backSlot (Paths.slot colors (.inl b)) = Paths.slot colors (.inl a) :=
  ⟨a.up hX hu hx ht,a.same_up hX hu hx ht,rfl,rfl,arm_up_slot a hX hu hx ht,rfl⟩

theorem arm_slot_full (turn : B → Fin (2^L)) (b : B) :
    (Placement.scopeAt turn u b _ _ (Paths.fits colors (.inl a))).K = Finset.univ := rfl

section Physical

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    {a : r.X.Arm m u r.x} {b : r'.X.Arm m u' r'.x} (h : a.Same b)

include hr hr' hw hw' h

theorem arm_points (seed : w.2 = w'.2) :
    let j := Paths.slot colors (.inl a)
    let j' := Paths.slot colors (.inl b)
    HEq (((placement node d hn).data w j.1 (Route.source j.2)).point ω)
      (((placement node' d hn).data w' j'.1 (Route.source j'.2)).point ω) := by
  intro j j'
  have ha := path_point node d hn r hr w hw (.inl a)
  have hb := path_point node' d hn r' hr' w' hw' (.inl b)
  refine (heq_of_eq ha).trans (HEq.trans ?_ (heq_of_eq hb.symm))
  rw [seed]
  obtain ⟨hs,ht⟩ := h.blocks r.cuts r'.cuts
  exact same_origin d _ _ _ h.distance h.level hs ht

theorem arm_policies (α : I → ℝ) :
    pathPolicy (placement node d hn) w d u α (Paths.slot colors (.inl a)) =
      pathPolicy (placement node' d hn) w' d u' α (Paths.slot colors (.inl b)) := by
  rw [pathPolicy_arm node d hn r hr w hw α a,pathPolicy_arm node' d hn r' hr' w' hw' α b]
  simp only [Arm.blockIndex,h.height,h.direction,h.left,h.distance,h.ranks]

theorem arm_scans (seed : w.2 = w'.2) (α : I → ℝ) :
    let j := Paths.slot colors (.inl a)
    let j' := Paths.slot colors (.inl b)
    let A := (placement node d hn).data w j.1 (Route.source j.2)
    let A' := (placement node' d hn).data w' j'.1 (Route.source j'.2)
    HEq (A.scan (pathPolicy (placement node d hn) w d u α j) a.scope ω)
      (A'.scan (pathPolicy (placement node' d hn) w' d u' α j') b.scope ω) := by
  intro j j' A A'
  have preserve {k k' : Fin (Full.cap m)} {F : Origin P Ω k}
      {G : Origin P Ω k'} {p p' : Policy} (hk : k = k')
      (he : HEq (F.point ω) (G.point ω)) (hp : p = p') :
      HEq (F.scan p (Origin.full k) ω) (G.scan p' (Origin.full k') ω) := by
    subst k' p'
    exact Origin.scan_eq (eq_of_heq he) p _
  exact preserve (F := A) (G := A') h.distance
    (arm_points node node' d hn r r' hr hr' w w' hw hw' h seed)
    (arm_policies node node' d hn r r' hr hr' w w' hw hw' h α)

/-- Either endpoint can reconstruct the other's full observation.
Use the symmetric witness to reverse the read. -/
theorem arm_read (seed : w.2 = w'.2) (α : I → ℝ) :
    let j := Paths.slot colors (.inl a)
    let j' := Paths.slot colors (.inl b)
    let A := (placement node d hn).data w j.1 (Route.source j.2)
    let A' := (placement node' d hn).data w' j'.1 (Route.source j'.2)
    Point.convert (A.scan (pathPolicy (placement node d hn) w d u α j) a.scope ω) =
      some (A'.scan (pathPolicy (placement node' d hn) w' d u' α j') b.scope ω) :=
  Point.convert_eq (arm_scans node node' d hn r r' hr hr' w w' hw hw' h seed α)

end Physical
end Cuts
end
end IntervalSums.RankData
