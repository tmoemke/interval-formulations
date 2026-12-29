/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesPair
public import IntervalSums.PatternRolesPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reserving the grid coordinates before choosing an objective

Every admissible role has a permanent position determined by the distance
table and the level. A schedule uses a subset of those positions. Restricting
to the roles on a port commutes with the inclusion into the reserved set.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated Flow Flow.System
noncomputable section

variable {m e : ℕ}

abbrev Reserved (k : Distance m) (h : ℕ) := {u : Role m // Active k h u}

def reserved (k : Distance m) (h : ℕ) : Reserved k h ↪ Role m :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem reserved_active (k : Distance m) (h : ℕ) (u : Reserved k h) :
    Active k h (reserved k h u) := u.property

theorem reserved_size (k : Distance m) (h : ℕ) :
    Fintype.card (Reserved k h) ≤ (m+1) * (8 * (m+1)) :=
  (Fintype.card_le_of_injective (reserved k h) (reserved k h).injective).trans (roles m).le

abbrev ReservedIncoming (k : Distance m) (h : ℕ) :=
  {z : Linked m // Active k h z.val}

def reservedSource (k : Distance m) (h : ℕ) : ReservedIncoming k h ↪ Reserved k h :=
  ⟨fun z => ⟨z.val.val,z.property⟩,
    fun _ _ he => by
      have h := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext h)⟩

def reservedChild {child up : Distance m} {h g : ℕ}
    (hk : Agrees child up h) (hg : g = h+1) : ReservedIncoming child h ↪ Reserved up g :=
  ⟨fun z => ⟨parent z.val,by rw [hg]; exact (active_parent hk _ z.property).1⟩,
    fun _ _ he => Subtype.ext (parent_injective (congrArg Subtype.val he))⟩

namespace Schedule

variable {n H D K : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    (d : Schedule P H D m B) (s : State n H D S B)

def reserve : d.Local s ↪ Reserved (d.distances s) s.1.level.val :=
  ⟨fun j => ⟨j.val,j.property.1⟩,
    fun _ _ h => by
      have he := congrArg Subtype.val h
      exact Subtype.ext he⟩

def reserveIncoming : d.Incoming s ↪ ReservedIncoming (d.distances s) s.1.level.val :=
  ⟨fun j => ⟨j.val,j.property.1⟩,
    fun _ _ h => by
      have he := congrArg Subtype.val h
      exact Subtype.ext he⟩

@[simp] theorem reserved_reserve (j : d.Local s) :
    reserved (d.distances s) s.1.level.val (d.reserve s j) = j.val := rfl

theorem reserve_fromSource :
    (d.fromSource s).trans (d.reserve s) =
      (d.reserveIncoming s).trans (reservedSource (d.distances s) s.1.level.val) := rfl

theorem reserve_fromSource_apply (j : d.Incoming s) :
    d.reserve s (d.fromSource s j) =
      reservedSource (d.distances s) s.1.level.val (d.reserveIncoming s j) := rfl

variable {s} {v : State n H D S B}

theorem reserve_fromChild (hv : Below v s)
    (hk : Agrees (d.distances v) (d.distances s) v.1.level.val)
    (hg : s.1.level.val = v.1.level.val + 1) :
    (d.fromChild hv hk).trans (d.reserve s) =
      (d.reserveIncoming v).trans (reservedChild hk hg) := rfl

/-- A live incoming role already witnesses that the child has a label. -/
theorem reserve_fromChild_apply (hv : Below v s)
    (hk : Agrees (d.distances v) (d.distances s) v.1.level.val) (j : d.Incoming v) :
    d.reserve s (d.fromChild hv hk j) =
      reservedChild hk (hv j.property.2.choose_spec.1).2.1 (d.reserveIncoming v j) := rfl

variable (s) {k : Distance m}

/-- Use a common distance table even when the schedule is a parameter. -/
def reserveAt (hd : d.distances s = k) : d.Local s ↪ Reserved k s.1.level.val :=
  ⟨fun j => ⟨j.val,hd ▸ j.property.1⟩,
    fun _ _ h => by
      have he := congrArg Subtype.val h
      exact Subtype.ext he⟩

@[simp] theorem reserveAt_self : d.reserveAt s rfl = d.reserve s := rfl

theorem reserve_change (d' : Schedule P H D m B) (hd : d.distances s = k)
    (hd' : d'.distances s = k) (j : d.Local s) (j' : d'.Local s) :
    d.reserveAt s hd j = d'.reserveAt s hd' j' ↔ j.val = j'.val :=
  ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩

theorem reserve_coordinate (c : Fin 16 ↪ Fin e) (j : d.Local s) (a : Bool) :
    paired (reserved (d.distances s) s.1.level.val) c (d.distances s) s.1.level.val
      (d.reserve s j,a) = coordinate c (d.distances s) s.1.level.val j.val a := rfl

theorem coordinate_change (d' : Schedule P H D m B) (hd : d.distances s = d'.distances s)
    (c : Fin 16 ↪ Fin e) (j : d.Local s) (j' : d'.Local s) (a a' : Bool) :
    paired (reserved (d.distances s) s.1.level.val) c (d.distances s) s.1.level.val
      (d.reserve s j,a) =
      paired (reserved (d'.distances s) s.1.level.val) c (d'.distances s) s.1.level.val
        (d'.reserve s j',a') ↔ j.val = j'.val ∧ a = a' := by
  rw [d.reserve_coordinate,d'.reserve_coordinate,hd]
  exact ⟨fun he => coordinate_inj he,fun ⟨hu,ha⟩ => by rw [hu,ha]⟩

variable {s} {turn : B → Fin (2^K)} {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {t : Tuple P X δ H D W} [DecidableEq (Tuple P X δ H D W)]
    {x : Flow.Tree (Tuple P X δ H D W)}

/-- There is no dependence on an address or its weight in this port map. -/
theorem reserve_atPort (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hx : (grammar P X δ H D W).Valid s x)
    (ht : 0 < x.count t) (i : Port) (hi : (grammar P X δ H D W).port t i = some v)
    (j : d.Incoming v) :
    (d.reserve (src t) (d.atPort hK hw hd hx ht i hi j)).val =
      if src t = v then j.val.val else parent j.val := by
  by_cases he : src t = v
  · subst v
    simp [reserve,atPort,fromSource]
  obtain ⟨z,hz⟩ := j.property.2
  simp only [reserve,atPort,dif_neg he,atChild,dif_neg hz.1,fromChild,
    Function.Embedding.coeFn_mk,if_neg he]

theorem reserve_address_port [Fintype Z] (hK : m + Full.cap m ≤ K)
    (hw : TurnRead.Carries W turn) (hd : d.distances = distancesAt m turn)
    (hx : (grammar P X δ H D W).Valid s x) (ht : 0 < x.count t)
    (i : Port) (hi : (grammar P X δ H D W).port t i = some v) (j : d.Incoming v) :
    let a := d.reserve (src t) (d.atPort hK hw hd hx ht i hi j)
    (d.group (src t) (reserved (d.distances (src t)) (src t).1.level.val a)).law
      v.1.lo.val (v.1.hi.val+1) = d.address v j.val.val :=
  d.address_port hK hw hd hx ht i hi j

theorem reserve_port_change (d' : Schedule P H D m B)
    (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hd' : d'.distances = distancesAt m turn)
    (hx : (grammar P X δ H D W).Valid s x) (ht : 0 < x.count t)
    (i : Port) (hi : (grammar P X δ H D W).port t i = some v)
    (j : d.Incoming v) (j' : d'.Incoming v) (hj : j.val = j'.val) :
    d.reserveAt (src t) (congrFun hd (src t)) (d.atPort hK hw hd hx ht i hi j) =
      d'.reserveAt (src t) (congrFun hd' (src t)) (d'.atPort hK hw hd' hx ht i hi j') := by
  apply Subtype.ext
  exact (d.reserve_atPort hK hw hd hx ht i hi j).trans
    ((congrArg (fun z : Linked m => if src t = v then z.val else parent z) hj).trans
      (d'.reserve_atPort hK hw hd' hx ht i hi j').symm)

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles
