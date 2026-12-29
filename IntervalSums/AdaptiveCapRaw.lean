/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapColumns
public import IntervalSums.AdaptiveCellPT
public import IntervalSums.MachineDistinctRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Binary input and output for the capacity printer

Each original production lists its pivot capacity, operation, slot,
ordered parts and additive output. The slot accompanies each child name.
The sizes of multiplicities and capacities are their binary lengths.
No expanded states, test answers or paths are included in the input. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine

namespace Cmd

def opens : Cmd → Bool
  | start _ => true
  | _ => false

def closes : Cmd → Bool
  | finish _ => true
  | _ => false

def interval : Cmd → Cell
  | add _ I _ => I
  | _ => ⟨0,0⟩

def amount : Cmd → ℕ
  | add _ _ k => k
  | _ => 0

def code (c : Cmd) : Tape :=
  Frame.encode [c.opens] (Frame.encode [c.closes] (Frame.encode (field c.pivot)
    (Frame.encode c.interval.code (field c.amount))))

end Cmd

def wire (w : Batch) : Tape := field w.b ++ Frame.encode w.l.code w.r.code

theorem wire_inj : Function.Injective wire := by
  rintro ⟨l,r,b⟩ ⟨l',r',b'⟩ e
  obtain ⟨rfl,h⟩ := Codec.nat.prefix_injective (a:=b) (b:=b') e
  obtain ⟨u,v⟩ := frame_pair h
  have e : l = l' := View.code_inj u
  have d : r = r' := View.code_inj v
  subst l' r'
  rfl

variable {S R A : Type} {n : ℕ} {G : Grammar S R A} {L : Layout G n} {P : Config n}

def params (P : Config n) : Tape :=
  Frame.encode (field P.C) (Frame.encode (ticks P.h) P.cell.code)

namespace Book
open scoped Classical
noncomputable section
variable (B : Book L P)

def state (s : S) := Frame.encode (B.sk s) (L.slot s).code

def entry (t : R) :=
  Frame.encode (L.op t).code (Frame.encode (field (P.u (L.op t).pivot))
    (Listing.column G B.state B.rk B.ak B.value t))

def input :=
  Frame.encode (params P) (Frame.encode (table B.sk B.ss.data)
    (Frame.encode (table B.sk B.initial) (table B.entry B.tt.data)))

def node (x : S × Store P) := Frame.encode (B.sk x.1) (wire x.2.val)

def arc (t : L.Rule P) := Frame.encode (B.rk t.val.1) (wire t.val.2.val)

def col := Listing.column (L.expand P) B.node B.arc B.ak (B.value ∘ L.erase P)

def output := B.deck.sparse B.node B.arc B.ak (B.value ∘ L.erase P)

theorem node_inj : Function.Injective B.node := by
  intro x y he
  obtain ⟨e,g⟩ := frame_pair he
  exact Prod.ext (B.si e) (Subtype.ext (wire_inj g))

theorem arc_inj : Function.Injective B.arc := by
  intro x y he
  obtain ⟨e,g⟩ := frame_pair he
  exact Subtype.ext (Prod.ext (B.ri e) (Subtype.ext (wire_inj g)))

theorem col_inj : Function.Injective B.col := by
  intro x y he
  exact B.arc_inj (frame_pair he).1

theorem width (x : S × Store P) :
    (B.node x).length ≤ 2*(table B.sk B.ss.data).length + 3*bits P + 3 := by
  have hs := entry_length B.sk (B.ss.complete x.1)
  have hc : digits x.2.val.b ≤ digits P.T := Dot.digits_mono x.2.property.1
  have h (d : Bool) := View.code_bound (x.2.property.2 d).1 P.hc (x.2.property.2 d).2
  have a : x.2.val.l.code.length ≤ budget P.C P.T := h false
  have b : x.2.val.r.code.length ≤ budget P.C P.T := h true
  simp only [node,Frame.length_encode,wire,List.length_append,length_field,bits]
  omega

theorem count (k : ℕ) :
    (B.frontier k).length ≤ B.ss.data.length * 2 ^ bits P := by
  letI : Fintype S := Fintype.ofList B.ss.data B.ss.complete
  have es : Fintype.card S = B.ss.data.length := by
    have e : B.ss.data.toFinset = Finset.univ := by ext s; simp [B.ss.complete s]
    rw [← List.toFinset_card_of_nodup B.ss.nodup,e,Finset.card_univ]
  rw [← es,← List.toFinset_card_of_nodup (B.nodup_frontier k)]
  exact (Finset.card_le_univ _).trans (Layout.state_count P)

theorem frontier_bound (k : ℕ) :
    (table B.node (B.frontier k)).length ≤
      (B.ss.data.length * 2 ^ bits P) *
      (2*(2*(table B.sk B.ss.data).length + 3*bits P + 3)+1) := by
  unfold table
  apply (rows_bound _ (2*(table B.sk B.ss.data).length + 3*bits P + 3) ?_).trans
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ (B.count k)
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact B.width x

end
end Book
end IntervalSums.Adaptive.Cap
