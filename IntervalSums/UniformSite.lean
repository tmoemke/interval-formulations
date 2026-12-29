/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedTag
public import IntervalSums.PacketSignedSites
public import IntervalSums.PacketMarkOriginStart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering site fees from a single source block

A site is specified by the source height and index, the orientation
and the distance read at that source. Only occupied neighbors in
the retained distance range contribute.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Fee (n m : ℕ) := ℕ → Option Bool → Fin (Full.cap m) →
  Fin (n+1) → Fin (n+1) → (Anchor.Cell × Anchor.Cell) → ℝ

namespace Site
variable {n L m : ℕ} {I : Type} [Fintype I] (R : RankData n L) (D : Heights n I L)
    (M : ℕ) (F : Fee n m) (G : Site n L m)

def fee := F G.h.val G.dir G.d G.lo G.hi (D.weighted.bounds M G.h.val (G.view D M))

def tally := ∑ G : Site n L m, if G.Realized R then G.fee D M F else 0

def atBlock (h x : ℕ) (dir : Option Bool) :=
  G.Realized R ∧ G.dir = dir ∧ G.h.val = h ∧ G.src R = x

variable (h x : ℕ) (dir : Option Bool) (d : Fin (Full.cap m))

def retained := dir = none ∨ 0 < d.val ∧ d.val / 2 < m

def range (L m h x : ℕ) (dir : Option Bool) : Fin (Full.cap m) :=
  match dir with
  | none => PatternRoles.singleton m
  | some a => PatternRoles.lookup L m h (Turns.memory _ x) (!a)

def make (h : Fin (L+1)) (x : ℕ) (dir : Option Bool) (d : Fin (Full.cap m)) :
    Site n L m :=
  ⟨h,dir,d,(ends R h x).1,(ends R h x).2,
    (ends R h (Cuts.dest x dir)).1,(ends R h (Cuts.dest x dir)).2⟩

private theorem adjacent {a : Bool} (hp : Cuts.present R h x (some a)) :
    Cuts.dest x (some a) ∈ R.occupied h ∧
    (if a then Cuts.dest x (some a)+1 = x else x+1 = Cuts.dest x (some a)) := by
  obtain ⟨y,hy,hne⟩ := hp
  rw [Cuts.dest_eq hne]
  exact ⟨hy,by cases a <;> exact hne⟩

theorem make_atBlock (hh : h ≤ L) (hx : x ∈ R.occupied h)
    (hd : d = range L m h x dir) (hr : retained dir d) (hp : Cuts.present R h x dir) :
    (make R ⟨h,Nat.lt_succ_of_le hh⟩ x dir d).atBlock R h x dir := by
  have hy : Cuts.dest x dir ∈ R.occupied h := by
    cases dir
    · exact hx
    · exact (adjacent R h x hp).1
  have hu : R.index h (ends R h x).1 = x :=
    (R.mem_block hx _).mp ⟨le_rfl,(R.block _ _).nonempty⟩
  have hv : R.index h (ends R h (Cuts.dest x dir)).1 = Cuts.dest x dir :=
    (R.mem_block hy _).mp ⟨le_rfl,(R.block _ _).nonempty⟩
  refine ⟨?_,rfl,rfl,hu⟩
  dsimp only [Realized,src,dst,make]
  rw [hu,hv]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  cases dir with
  | none => exact ⟨hd,rfl⟩
  | some a =>
    have hb := (adjacent R h x hp).2
    have hc := hr.resolve_left (by simp)
    exact ⟨hc.1,hc.2,hb,hd.trans (PatternRoles.lookup_opposite L m h hb).symm⟩

theorem atBlock_spec (hd : d = range L m h x dir) (hg : G.atBlock R h x dir) :
    retained dir d ∧ Cuts.present R h x dir ∧
    ∃ hh : h ≤ L, G = make R ⟨h,Nat.lt_succ_of_le hh⟩ x dir d := by
  obtain ⟨⟨hl,hu,hl',hu',ha⟩,hdir,rfl,rfl⟩ := hg
  rw [hdir] at ha
  have hc : G.d = d ∧ G.dst R = Cuts.dest (G.src R) dir ∧
      retained dir d ∧ Cuts.present R G.h.val (G.src R) dir := by
    cases dir with
    | none => exact ⟨ha.1.trans hd.symm,ha.2.symm,.inl rfl,trivial⟩
    | some a =>
      obtain ⟨h₁,h₂,hne,he⟩ := ha
      have hd' : G.d = d := he.trans ((PatternRoles.lookup_opposite L m G.h.val hne).trans hd.symm)
      have hne' : if !a then G.src R + 1 = G.dst R else G.dst R + 1 = G.src R := by
        cases a <;> exact hne
      refine ⟨hd',(Cuts.dest_eq hne').symm,?_,G.dst R,R.index_mem _ _,hne'⟩
      rw [← hd']
      exact .inr ⟨h₁,h₂⟩
  obtain ⟨hd',hy,hret,hpres⟩ := hc
  rw [hy] at hl' hu'
  exact ⟨hret,hpres,Nat.le_of_lt_succ G.h.isLt,Site.ext rfl hdir hd'
    (Fin.ext hl.symm) (Fin.ext hu.symm) (Fin.ext hl'.symm) (Fin.ext hu'.symm)⟩


theorem fee_sum (hx : x ∈ R.occupied h) (hd : d = range L m h x dir) :
    (∑ G : Site n L m, if G.atBlock R h x dir then G.fee D M F else 0) =
      if h ≤ L ∧ retained dir d ∧ Cuts.present R h x dir then
        F h dir d (ends R h x).1 (ends R h x).2
          (Cuts.blockCells D.weighted h (R.block h x) (R.block h (Cuts.dest x dir))
            (D.T h) d M)
      else 0 := by
  split
  · rename_i hyes
    obtain ⟨hh,hr,hp⟩ := hyes
    let G := make R ⟨h,Nat.lt_succ_of_le hh⟩ x dir d
    have hg := make_atBlock R h x dir d hh hx hd hr hp
    rw [sum_eq_single_of_mem G (mem_univ _)]
    · rw [if_pos hg]
      rfl
    intro G' _ hne
    refine if_neg fun h' => ?_
    obtain ⟨_,_,_,he⟩ := atBlock_spec R G' h x dir d hd h'
    exact hne he
  rename_i hno
  exact sum_eq_zero fun G _ => if_neg fun hg => by
    obtain ⟨hr,hp,hh,_⟩ := atBlock_spec R G h x dir d hd hg
    exact hno ⟨hh,hr,hp⟩

end Site
end
end IntervalSums.TurnRead.Physical.Direct
