/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StateOnce
public import IntervalSums.PatternRolesReserve
public import IntervalSums.CertifiedRouting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Fixed injections of all incoming lists into the reserved roles

The port determines the relative depth of the supporting computation.
This depends only on the tuple, regardless of which sample witnesses
its occurrence and which objective activates the list. An unlabeled
zero-arc continuation has no incoming role. A unary transition uses
the left port even when its only nonempty interval is on the right.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated Flow Flow.System
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m n H D K : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {turn : B → Fin (2^K)} {s u : State n H D S B} {v : Tuple P X δ H D W}

abbrev IncomingAt (m : ℕ) (turn : B → Fin (2^K)) (s : State n H D S B) :=
  {z : Linked m // s.2 ≠ none ∧ Active (distancesAt m turn s) s.1.level.val z.val}

theorem incoming_empty (hs : s.2 = none) : IsEmpty (IncomingAt m turn s) :=
  ⟨fun j => j.property.1 hs⟩

def portStep : Port → ℕ
  | .source => 0
  | .left | .right => 1

def portRole (i : Port) (z : Linked m) : Role m :=
  match i with
  | .source => z.val
  | .left | .right => parent z

theorem portRole_injective (i : Port) : Function.Injective (portRole (m := m) i) := by
  cases i
  · exact Subtype.val_injective
  · exact parent_injective
  · exact parent_injective

theorem portRole_depth (i : Port) (z : Linked m) :
    (portRole i z).1.val + portStep i = z.val.1.val := by
  cases i
  · rfl
  · exact depth z
  · exact depth z

theorem portRole_pattern (i : Port) (z : Linked m) : (portRole i z).2 = z.val.2 := by
  cases i <;> rfl

/-- The geometric side of a nonempty child. For a unary move the
ordinary move, rather than the port name, selects the interval. -/
def portSide (v : Tuple P X δ H D W) : Port → Bool
  | .source => false
  | .left => match Ordinary.move (base v) with
    | .right => true
    | _ => false
  | .right => true

theorem outgoing_interval {i : Port} (hi : (grammar P X δ H D W).port v i = some u)
    (ho : i ≠ .source) (hl : u.2 ≠ none) :
    u.1.lo.val = (if portSide v i then pivotAt v else (src v).1.lo.val) ∧
    u.1.hi.val + 1 = (if portSide v i then (src v).1.hi.val + 1 else pivotAt v) := by
  obtain ⟨⟨⟨⟨s,a,b⟩,hr⟩,z,p,q⟩,he⟩ := v
  change Ordinary.Rule _ _ _ s a b at hr
  change Extra W s a b z p q at he
  cases hr with
  | stop => cases i <;> contradiction
  | step =>
    cases he
    cases i
    · contradiction
    · cases hi
      exact (hl rfl).elim
    · cases hi
  | left w h l r | right w h l r =>
    cases i
    · contradiction
    · cases hi
      simp [portSide,pivotAt,Ordinary.src,l,r]
    · cases hi
  | split t a x y h h' l r j j' =>
    cases i
    · contradiction
    · cases hi
      simp [portSide,pivotAt,Ordinary.src,l,j,h]
    · cases hi
      simp [portSide,pivotAt,Ordinary.src,r,j',h]

theorem outgoing_kid {i : Port} (hi : (grammar P X δ H D W).port v i = some u)
    (ho : i ≠ .source) : (kids v).Has u := by
  cases i with
  | source => contradiction
  | left | right =>
    simp only [System.port,grammar] at hi
    cases hk : kids v <;> simp [hk,Branch.Has] at hi ⊢ <;> simp [hi]

section Occurrence

variable [DecidableEq (Tuple P X δ H D W)]

def Occurs (v : Tuple P X δ H D W) : Prop :=
  ∃ s y, (grammar P X δ H D W).Valid s y ∧ 0 < y.count v

theorem occurs_of_valid {y : Flow.Tree (Tuple P X δ H D W)}
    (hy : (grammar P X δ H D W).Valid s y) (hv : 0 < y.count v) : Occurs v :=
  ⟨s,y,hy,hv⟩

private theorem valid_src {y : Flow.Tree (Tuple P X δ H D W)}
    (hy : (grammar P X δ H D W).Valid s y) (hv : 0 < y.count v) :
    ∃ z, (grammar P X δ H D W).Valid (src v) z := by
  induction hy with
  | leaf t e =>
    obtain rfl := Flow.Tree.count_leaf_pos.mp hv
    exact ⟨_,.leaf t e⟩
  | unary t e h ih =>
    rcases Flow.Tree.count_unary_pos.mp hv with rfl|hp
    · exact ⟨_,.unary t e h⟩
    · exact ih hp
  | split t e h h' ih ih' =>
    rcases Flow.Tree.count_split_pos.mp hv with rfl|hp|hp
    · exact ⟨_,.split t e h h'⟩
    · exact ih hp
    · exact ih' hp

theorem Occurs.span (hv : Occurs v) : (src v).1.lo.val ≤ (src v).1.hi.val := by
  obtain ⟨_,_,hy,ht⟩ := hv
  obtain ⟨z,hz⟩ := valid_src hy ht
  exact (Ordinary.node_rectangle (forget_valid hz)).1

theorem Occurs.child_span (hv : Occurs v) (hu : (kids v).Has u) :
    u.1.lo.val ≤ u.1.hi.val := by
  obtain ⟨_,_,hy,ht⟩ := hv
  obtain ⟨w,hw,hs⟩ := hy.child_exists ht hu
  change src w = u at hs
  rw [← hs]
  exact (occurs_of_valid hy hw).span

/-- This also covers both orientations of a gap and a zero-arc move. -/
theorem Occurs.pivot (hv : Occurs v) :
    (src v).1.lo.val ≤ pivotAt v ∧ pivotAt v ≤ (src v).1.hi.val + 1 := by
  have hs := hv.span
  have hc := fun z h => hv.child_span (u := z) h
  obtain ⟨⟨⟨⟨s,a,b⟩,hr⟩,z,p,q⟩,he⟩ := v
  change Ordinary.Rule _ _ _ s a b at hr
  change s.lo.val ≤ s.hi.val at hs
  change ∀ t, (pair p q b).Has t → t.1.lo.val ≤ t.1.hi.val at hc
  cases hr with
  | stop | left | right => simp [pivotAt,Ordinary.src]; exact Nat.le_succ_of_le hs
  | step _ _ _ h => simp [pivotAt,Ordinary.src,h]; exact Nat.le_succ_of_le hs
  | split t a x y h h' l r j j' =>
    have hl := hc (x,p) (Or.inl rfl)
    have hu := hc (y,q) (Or.inr rfl)
    simp only [l,r,j,j',Fin.val_castSucc,Fin.val_succ] at hl hu
    simp [pivotAt,Ordinary.src,h]
    exact ⟨Nat.le_succ_of_le hl,Nat.le_of_succ_le hu⟩

variable (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hv : Occurs v) (i : Port) (hi : (grammar P X δ H D W).port v i = some u)

include hK hw hv hi in
theorem port_inherited (hl : u.2 ≠ none) (ho : i ≠ .source) :
    (src v).2 ≠ none ∧ (src v).1.level.val = u.1.level.val + 1 ∧
    Agrees (distancesAt m turn u) (distancesAt m turn (src v)) u.1.level.val := by
  obtain ⟨s,y,hy,ht⟩ := hv
  obtain ⟨hb,hf⟩ := Schedule.occupied hw hy ht (outgoing_kid hi ho)
  exact ⟨(hb hl).1,(hb hl).2.1,inherited hK hb hf hl⟩

include hK hw hv hi in
theorem port_active (j : IncomingAt m turn u) :
    Active (distancesAt m turn (src v)) (src v).1.level.val (portRole i j.val) := by
  by_cases e : i = .source
  · subst i
    have hu : src v = u := Option.some.inj hi
    rw [hu]
    exact j.property.2
  obtain ⟨_,hg,hk⟩ := port_inherited hK hw hv i hi j.property.1 e
  have he : portRole i j.val = parent j.val := by cases i <;> first | rfl | contradiction
  rw [hg,he]
  exact (active_parent hk _ j.property.2).1

/-- All data-dependent hypotheses are proofs. The function on the
underlying roles is just `portRole i`. -/
def reservedPort :
    IncomingAt m turn u ↪ Reserved (distancesAt m turn (src v)) (src v).1.level.val where
  toFun j := ⟨portRole i j.val,port_active hK hw hv i hi j⟩
  inj' _ _ e := Subtype.ext (portRole_injective i (congrArg Subtype.val e))

theorem reservedPort_val (j : IncomingAt m turn u) :
    (reservedPort hK hw hv i hi j).val = portRole i j.val := rfl

/-- The parameters needed to identify the incoming list on either
kind of edge. The outgoing interval is half open. -/
structure PortMatch (turn : B → Fin (2^K)) (v : Tuple P X δ H D W)
    (i : Port) (u : State n H D S B) (j : IncomingAt m turn u) (r : Role m) : Prop where
  source : (src v).2 ≠ none
  level : (src v).1.level.val = u.1.level.val + portStep i
  target : height (src v).1.level.val r = height u.1.level.val j.val.val
  depth : r.1.val + portStep i = j.val.val.1.val
  pattern : r.2.1 = j.val.val.2.1
  band : r.2.2 = j.val.val.2.2
  dist : ∀ a, distance (distancesAt m turn (src v)) (src v).1.level.val r a =
      distance (distancesAt m turn u) u.1.level.val j.val.val a
  exponent : common (distancesAt m turn (src v)) (src v).1.level.val r =
      common (distancesAt m turn u) u.1.level.val j.val.val
  resolution : q (distancesAt m turn (src v)) (src v).1.level.val r =
      q (distancesAt m turn u) u.1.level.val j.val.val
  nonterminal : i ≠ .source →
      r.1.val < common (distancesAt m turn (src v)) (src v).1.level.val r
  interval : i ≠ .source →
    u.1.lo.val = (if portSide v i then pivotAt v else (src v).1.lo.val) ∧
    u.1.hi.val + 1 = (if portSide v i then (src v).1.hi.val + 1 else pivotAt v)

theorem reservedPort_match (j : IncomingAt m turn u) :
    PortMatch turn v i u j (reservedPort hK hw hv i hi j).val := by
  rw [reservedPort_val]
  by_cases e : i = .source
  · subst i
    have hu : src v = u := Option.some.inj hi
    subst u
    exact ⟨j.property.1,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl,
      fun h => (h rfl).elim,fun h => (h rfl).elim⟩
  obtain ⟨hl,hg,hk⟩ := port_inherited hK hw hv i hi j.property.1 e
  have he : portRole i j.val = parent j.val := by cases i <;> first | rfl | contradiction
  have ht : portStep i = 1 := by cases i <;> first | rfl | contradiction
  rw [he]
  refine ⟨hl,by rw [ht,hg],by rw [hg,height_parent],by rw [ht]; exact depth _,
    rfl,rfl,?_,?_,?_,?_,fun ho => outgoing_interval hi ho j.property.1⟩
  · intro a
    rw [hg,distance_parent hk]
  · rw [hg,common_parent hk]
  · rw [q,q,hg,common_parent hk]
  · intro _
    rw [hg]
    exact (active_parent hk _ j.property.2).2

omit [DecidableEq (Tuple P X δ H D W)] in
theorem PortMatch.slot_count {j : IncomingAt m turn u} {r : Role m}
    (h : PortMatch turn v i u j r) :
    slots (q (distancesAt m turn (src v)) (src v).1.level.val r)
        (r.1.val + portStep i) r.2.2.val =
      slots (q (distancesAt m turn u) u.1.level.val j.val.val)
        j.val.val.1.val j.val.val.2.2.val := by
  rw [h.resolution,h.depth,h.band]

theorem reservedPort_source (j : IncomingAt m turn (src v)) :
    (reservedPort hK hw hv .source (u := src v) rfl j).val = j.val.val := rfl

theorem reservedPort_child (j : IncomingAt m turn u) (ho : i ≠ .source) :
    (reservedPort hK hw hv i hi j).val = parent j.val := by
  cases i <;> first | rfl | contradiction

omit [DecidableEq (Tuple P X δ H D W)] in
theorem outgoing_law {Y : Type} [Fintype Z] (A : GridFit.PairAddress P Y)
    {i : Port} (hi : (grammar P X δ H D W).port v i = some u)
    (ho : i ≠ .source) (hl : u.2 ≠ none) :
    A.v (src v).1.lo.val (pivotAt v) ((src v).1.hi.val+1) (portSide v i) =
      A.law u.1.lo.val (u.1.hi.val+1) := by
  obtain ⟨hl,hr⟩ := outgoing_interval hi ho hl
  rw [hl,hr,GridFit.PairAddress.v]
  split <;> rfl

theorem reservedPort_valid {y : Flow.Tree (Tuple P X δ H D W)}
    (hy : (grammar P X δ H D W).Valid s y) (ht : 0 < y.count v)
    (j : IncomingAt m turn u) :
    PortMatch turn v i u j
      (reservedPort hK hw (occurs_of_valid hy ht) i hi j).val :=
  reservedPort_match hK hw _ i hi j

end Occurrence

section Shifted
variable [Fintype I] (P : Instance n A S I Z) {ε : ℝ}
    (V : Scale.Reduction n (Scale.scales P) ε) (k : ℕ)
    (hε : 0 < ε) (hε' : ε ≤ 1) {v : TurnRead.Choice P V k}
    {u : State n V.H (Scale.digits ε) S (Fin (2^k))}

def Picked (v : TurnRead.Choice P V k) : Prop :=
  ∃ ω, 0 < (TurnRead.pick P V k hε hε' ω).count v

theorem picked_occurs (hv : Picked P V k hε hε' v) : Occurs v := by
  obtain ⟨ω,hω⟩ := hv
  exact occurs_of_valid (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec.1.2 hω

variable (hK : m + Full.cap m ≤ k) (hv : Picked P V k hε hε' v)
    (i : Port) (hi : (TurnRead.base P V k).port v i = some u)

/-- One embedding per grammar tuple and port. Its definition does not
choose a sample from the existential occurrence witness. -/
def pickPort :
    IncomingAt m id u ↪ Reserved (TurnRead.Physical.distances P V m v)
      (TurnRead.Physical.level P V v) :=
  reservedPort hK (TurnRead.carries k) (picked_occurs P V k hε hε' hv) i hi

theorem pickPort_val (j : IncomingAt m id u) :
    (pickPort P V k hε hε' hK hv i hi j).val = portRole i j.val := rfl

theorem pickPort_match (j : IncomingAt m id u) :
    PortMatch id v i u j (pickPort P V k hε hε' hK hv i hi j).val :=
  reservedPort_match hK (TurnRead.carries k) (picked_occurs P V k hε hε' hv) i hi j

include hv hi in
theorem picked_port :
    ∃ w : TurnRead.Choice P V k, Picked P V k hε hε' w ∧ src w = u := by
  obtain ⟨ω,hω⟩ := hv
  obtain ⟨w,⟨hw,hs⟩,_⟩ := TurnRead.port_unique P V k hε hε' ω hω hi
  exact ⟨w,⟨ω,hw⟩,hs⟩

end Shifted
end
end IntervalSums.Upper.NamedKey.PatternRoles
