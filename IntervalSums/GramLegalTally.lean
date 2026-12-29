/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPacketPrice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a site fee on an arbitrary legal occurrence

The current tuple determines the source cuts, its height and the retained
distance. A singleton requires no other data. For an adjacent block we
only need to know whether it exists and, if it does, the common width
exponent. The endpoint rule itself may depend on the objective.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Tally
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)]

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)

variable (D : Heights n I V.H) (R : RankData n V.H) (v : Choice P V k)

local notation "owner" => src v
local notation "u" => level P V v
local notation "x₀" => R.index u (owner).1.lo
local notation "B" => R.block u x₀

def covers (h : Fin (V.H+1)) (c : Fin (n+1)) : Prop :=
  (owner).2 ≠ none ∧ h.val = u ∧ (owner).1.lo.val ≤ c.val ∧ c.val ≤ (owner).1.hi.val

variable {ω : Legal (base P V k)} (hv : labelled P V v ω)
    (hr : ∀ t, R.r t = TurnRead.rank ω.val t)

include hv hr

theorem block_bounds :
    (B).lo = (owner).1.lo.val ∧ (B).hi + 1 = (owner).1.hi.val + 1 := by
  obtain ⟨_,_,_,hc⟩ := canonical_subtree ω.property hr hv.1 hv.2
  exact hc.endpoints (R.index_mem _ _)

theorem distance (hk : Full.cap m ≤ k) (dir : Option Bool) :
    sourceDistance P V m v u dir = Site.range V.H m u x₀ dir := by
  cases dir with
  | none => rfl
  | some a =>
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hv.2
    have he := occupied_memory ω.property hv.1 hb
    rw [← hr] at he
    have hp : (owner).2 = some (Turns.memory k x₀) := hb.trans (congrArg some he)
    have h₀ : 0 + Full.cap m ≤ k := by omega
    change distancesAt m id (owner) (owner).1.level.val (!a) = _
    rw [distancesAt,hp,Option.map_some,Option.getD_some,Nat.sub_self,id_eq,
      ancestor_memory h₀,pow_zero,Nat.div_one]
    rfl

theorem atBlock (dir : Option Bool) (G : Site n V.H m) :
    G.atBlock R u x₀ dir ↔ G.Realized R ∧ G.dir = dir ∧ covers v G.h G.lo := by
  unfold Site.atBlock covers
  rw [and_iff_right hv.2]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hh
  obtain ⟨hl,hu⟩ := block_bounds R v hv hr
  unfold Site.src
  rw [hh,← hl,← Nat.succ.inj hu]
  exact (R.mem_block (R.index_mem u (owner).1.lo) G.lo).symm

omit hv hr

def observed (a : Bool) : Option ℕ :=
  if Cuts.present R u x₀ (some a) then
    some (Cuts.blockScales B (R.block u (Cuts.dest x₀ (some a))) (D.T u)).2
  else none

def spanCode (e : Bool → Option ℕ) : Option Bool → Option ℕ
  | none => some (Grid.exponent (D.T u ((owner).1.hi.val+1) - D.T u (owner).1.lo.val))
  | some a => e a

def cells (M : ℕ) (d : Fin (Full.cap m)) (c : ℕ) : Anchor.Cell × Anchor.Cell :=
  let l := D.T u (owner).1.lo.val
  let r := D.T u ((owner).1.hi.val+1)
  let g : ℝ := 2^c
  let o := Grid.origin g l
  let tag : ShortHeader.Tag m := (d,0,0)
  D.weighted.bounds M u ⟨tag,Grid.exponent (r-l),c,o,ShortHeader.boundary M tag g o l,
    ShortHeader.boundary M tag g o r⟩

variable (M : ℕ) (F : Fee n m) (e : Bool → Option ℕ)

local notation "dist" => sourceDistance P V m v u

def bill (dir : Option Bool) : ℝ :=
  if (owner).2 ≠ none ∧ u ≤ V.H ∧ Site.retained dir (dist dir) then
    (spanCode D v e dir).elim 0 (fun c =>
      F u dir (dist dir) (owner).1.lo (owner).1.hi (cells D v M (dist dir) c))
  else 0

def charge := ∑ dir, bill D v M F e dir

def Accurate : Prop :=
  ∀ a : Bool, Site.retained (some a) (dist (some a)) → e a = observed D R v a

include hv hr

theorem span_eq (ha : Accurate (m := m) D R v e) (dir : Option Bool)
    (hd : Site.retained dir (dist dir)) :
    spanCode D v e dir = if Cuts.present R u x₀ dir then
      some (Cuts.blockScales B (R.block u (Cuts.dest x₀ dir)) (D.T u)).2 else none := by
  cases dir with
  | none =>
    obtain ⟨hl,hu⟩ := block_bounds R v hv hr
    simp [spanCode,Cuts.present,Cuts.dest,Cuts.blockScales,hl,hu]
  | some a => exact ha a hd

theorem cells_eq (dir : Option Bool) :
    let C := R.block u (Cuts.dest x₀ dir)
    cells D v M (dist dir) (Cuts.blockScales B C (D.T u)).2 =
      Cuts.blockCells D.weighted u B C (D.T u) (dist dir) M := by
  intro C
  obtain ⟨hl,hu⟩ := block_bounds R v hv hr
  simp only [cells,Cuts.blockCells,Cuts.blockScales,ShortHeader.absolute,Grid.width,hl,hu]

theorem bill_eq (hk : Full.cap m ≤ k) (ha : Accurate (m := m) D R v e) (dir : Option Bool) :
    bill D v M F e dir =
      ∑ G : Site n V.H m, if G.atBlock R u x₀ dir then G.fee D M F else 0 := by
  rw [Site.fee_sum R D M F _ _ dir (dist dir) (R.index_mem _ _) (distance R v hv hr hk dir),bill]
  by_cases hd : Site.retained dir (dist dir)
  · obtain ⟨hl,hu⟩ := block_bounds R v hv hr
    have hl' : (ends R u x₀).1 = (owner).1.lo := Fin.ext hl
    have hu' : (ends R u x₀).2 = (owner).1.hi := Fin.ext (Nat.succ.inj hu)
    rw [span_eq D R v hv hr e ha dir hd]
    by_cases hp : Cuts.present R u x₀ dir
    · by_cases hh : u ≤ V.H
      · rw [if_pos ⟨hv.2,hh,hd⟩,if_pos hp,if_pos ⟨hh,hd,hp⟩,Option.elim_some,
          hl',hu',cells_eq (m := m) D R v hv hr M dir]
      simp [hh]
    simp [hp]
  simp [hd]

omit hv in
theorem charge_eq (hk : Full.cap m ≤ k) (hc : 0 < ω.val.count v)
    (ha : (owner).2 ≠ none → Accurate (m := m) D R v e) :
    charge D v M F e =
      ∑ G : Site n V.H m, if G.Realized R ∧ covers v G.h G.lo then G.fee D M F else 0 := by
  by_cases hl : (owner).2 ≠ none
  · have ho : labelled P V v ω := ⟨hc,hl⟩
    simp only [charge,bill_eq D R v ho hr M F e hk (ha hl),atBlock R v ho hr]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    rw [sum_eq_single_of_mem G.dir (mem_univ _)]
    · simp
    intro dir _ hne
    exact if_neg fun h => hne h.2.1.symm
  simp [charge,bill,covers,hl]

end
end IntervalSums.TurnRead.Physical.Build.Closed.Tally
