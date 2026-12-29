/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCodecScale
public import IntervalSums.UniformCoverSeed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An endpoint rule from the two comparison replies

Offsets are measured from the left edge of the physical cover. If the
comparisons admit no position, both offsets are zero. Otherwise the two
offsets store the least admitted position and the cut just past the last
one. The comparisons may err, but their admitted positions still form an
interval even in the presence of ties.
-/
namespace IntervalSums.Upper.Uniform.Incidences
open Finset Classical
noncomputable section

variable {J : Type} [Fintype J] (g : Incidences J)

def offsets (a b : ℕ) :=
  let s := (range g.hi).filter (g.admit a b)
  if h : s.Nonempty then (s.min' h - g.lo,s.max' h + 1 - g.lo) else (0,0)

theorem offsets_le (a b : ℕ) :
    (g.offsets a b).1 ≤ g.hi - g.lo ∧ (g.offsets a b).2 ≤ g.hi - g.lo := by
  let s := (range g.hi).filter (g.admit a b)
  unfold offsets
  dsimp only
  split
  · rename_i h
    have hu := mem_range.mp (mem_filter.mp (max'_mem s h)).1
    have hl := min'_le_max' s h
    exact ⟨Nat.sub_le_sub_right (hl.trans hu.le) _,Nat.sub_le_sub_right hu _⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem offsets_iff (a b t : ℕ) :
    g.lo + (g.offsets a b).1 ≤ t ∧ t < g.lo + (g.offsets a b).2 ↔ g.admit a b t := by
  let s := (range g.hi).filter (g.admit a b)
  have he (ht : g.admit a b t) : t ∈ s := mem_filter.mpr ⟨mem_range.mpr ht.1.2,ht⟩
  unfold offsets
  dsimp only
  split
  · rename_i h
    have hl := (mem_filter.mp (min'_mem s h)).2
    have hu := (mem_filter.mp (max'_mem s h)).2
    dsimp only
    rw [Nat.add_sub_of_le hl.1.1,Nat.add_sub_of_le (Nat.le_succ_of_le hu.1.1)]
    exact ⟨fun h' => g.between hl hu h'.1 (Nat.le_of_lt_succ h'.2),
      fun ht => ⟨min'_le _ _ (he ht),Nat.lt_succ_of_le (le_max' _ _ (he ht))⟩⟩
  rename_i h
  exact iff_of_false (fun h' => not_lt_of_ge h'.1 h'.2) (fun ht => h ⟨t,he ht⟩)

theorem empty_offsets (a b : ℕ) (h : ∀ t, ¬g.admit a b t) :
    g.offsets a b = (0,0) := by
  simp [offsets,h]

end
end IntervalSums.Upper.Uniform.Incidences

namespace IntervalSums.TurnRead.Physical.Direct.Site
open Finset Classical Upper Upper.Uniform Upper.NamedKey.ExpandedPositions Comparison
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m : ℕ} {I : Type} [Fintype I] (D : Heights n I H) (α : I → ℝ)

def incidence (m h : ℕ) (o g : ℝ) : Incidences (I × Bool) :=
  ⟨fun j => if D.levels.height j.1 = h then α j.1 else 0,
    D.anchor,⌊o⌋₊,⌊o+2*g⌋₊,scale n m⟩

def number (n : ℕ) (x : ℝ) : Number (digits n) :=
  ⟨⌊x⌋₊ % 2^digits n,Nat.mod_lt _ (by positivity)⟩

theorem number_cut (x : Number (digits n)) : number n x.val = x := by
  apply Fin.ext
  exact (congrArg (· % 2^digits n) (Nat.floor_natCast x.val)).trans (Nat.mod_eq_of_lt x.isLt)

def rule (s : CoverSeed n m) : EndpointRule := fun h o g l u =>
  let A := incidence D α m h o g
  A.offsets (A.estimate s (number n l)) (A.estimate s (number n u))

theorem rule_eq (s : CoverSeed n m) (h : ℕ) (o g l u : ℝ) :
    rule D α s h o g l u =
      (incidence D α m h o g).offsets
        ((incidence D α m h o g).estimate s (number n l))
        ((incidence D α m h o g).estimate s (number n u)) := rfl

theorem rule_congr (s s' : CoverSeed n m) (h : ℕ) (o g l u l' u' : ℝ)
    (hl : (incidence D α m h o g).estimate s (number n l) =
      (incidence D α m h o g).estimate s' (number n l'))
    (hu : (incidence D α m h o g).estimate s (number n u) =
      (incidence D α m h o g).estimate s' (number n u')) :
    rule D α s h o g l u = rule D α s' h o g l' u' := by
  rw [rule_eq,rule_eq,hl,hu]

/-- Replacing the two boundary offsets is a function of the two replies
and the public grid parameters. No condition on the true endpoints is
required for this identity. -/
theorem replace_eq (s : CoverSeed n m) (M h : ℕ) (v : ShortHeader.View m) :
    let A := incidence D α m h v.origin (2^v.common)
    let p := A.offsets (A.estimate s (number n v.first.lo))
      (A.estimate s (number n v.last.lo))
    EndpointMode.replace (rule D α s) M h v =
      (EndpointMode.clip m M p.1,EndpointMode.clip m M p.2) := rfl

theorem replace_congr (s s' : CoverSeed n m) (M h : ℕ) (v w : ShortHeader.View m)
    (ho : v.origin = w.origin) (hg : v.common = w.common)
    (hl : (incidence D α m h v.origin (2^v.common)).estimate s (number n v.first.lo) =
      (incidence D α m h w.origin (2^w.common)).estimate s' (number n w.first.lo))
    (hu : (incidence D α m h v.origin (2^v.common)).estimate s (number n v.last.lo) =
      (incidence D α m h w.origin (2^w.common)).estimate s' (number n w.last.lo)) :
    EndpointMode.replace (rule D α s) M h v = EndpointMode.replace (rule D α s') M h w := by
  rw [replace_eq,replace_eq]
  rw [hl,hu,ho,hg]

section Site

variable (G : Site n H m) (D : Heights n I H) (α : I → ℝ) (s : CoverSeed n m)
    (M : ℕ) (R : RankData n H)

theorem incidence_view (ht : ∀ t, D.T G.h.val t = t) :
    incidence D α m G.h.val (G.view D M).origin (2^(G.view D M).common) = G.sketch D α := by
  change incidence D α m G.h.val
    (Grid.origin (Grid.width (G.span D)) (D.T G.h.val G.lo.val))
    (Grid.width (G.span D)) = _
  rw [ht,G.span_grid D ht]
  rfl

theorem origin_view (ht : ∀ t, D.T G.h.val t = t) :
    (G.view D M).origin = ((G.sketch D α).lo:ℝ) := by
  change Grid.origin (Grid.width (G.span D)) (D.T G.h.val G.lo.val) = _
  rw [ht,G.span_grid D ht]
  exact (coverLo_eq ..).symm

def offsets (s : CoverSeed n m) :=
  (G.sketch D α).offsets ((G.sketch D α).estimate s G.coverLower)
    ((G.sketch D α).estimate s G.coverUpper)

theorem rule_view (hg : G.Realized R) (ht : ∀ t, D.T G.h.val t = t)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hd : G.d.val/2 < m) :
    let v := G.view D M
    rule D α s G.h.val v.origin (2^v.common) v.first.lo v.last.lo = G.offsets D α s := by
  dsimp only
  obtain ⟨hl,hr⟩ := G.visible D M R hg ht hn hu hd
  rw [rule_eq,G.incidence_view D α M ht,hl,hr]
  change (G.sketch D α).offsets ((G.sketch D α).estimate s (number n G.coverLower.val))
    ((G.sketch D α).estimate s (number n G.coverUpper.val)) = _
  rw [number_cut,number_cut]
  rfl

theorem offset_fit (hg : G.Realized R) (ht : ∀ t, D.T G.h.val t = t)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hd : G.d.val/2 < m) :
    (G.offsets D α s).1 < 2 ^ ShortHeader.budget m M ∧
    (G.offsets D α s).2 < 2 ^ ShortHeader.budget m M := by
  have hw := (G.mesh_fit D M R hg ht hn hu hd).2
  rw [G.span_grid D ht] at hw
  have hh : (G.sketch D α).hi - (G.sketch D α).lo < 2 ^ ShortHeader.budget m M := by
    let l := G.lo.val
    let u := G.hi.val+1
    let a := G.left.val
    let b := G.right.val+1
    have hr : coverHi l u a b < coverLo l u a b + 2 ^ ShortHeader.budget m M := by
      rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,coverHi_eq,coverLo_eq]
      exact add_lt_add_right hw _
    change coverHi l u a b - coverLo l u a b < 2 ^ ShortHeader.budget m M
    have hp : 0 < 2 ^ ShortHeader.budget m M := by positivity
    omega
  have he := (G.sketch D α).offsets_le ((G.sketch D α).estimate s G.coverLower)
    ((G.sketch D α).estimate s G.coverUpper)
  exact ⟨he.1.trans_lt hh,he.2.trans_lt hh⟩

private theorem clipped_cell {o u : ℝ} {l j : ℕ} (hu : 0 ≤ u) (ho : o = l)
    (he : u = 1) (hj : j < 2 ^ ShortHeader.budget m M) :
    EndpointMode.cell (m := m) (P := M) o u hu (EndpointMode.clip m M j) =
      (⟨((l+j:ℕ):ℝ),1,zero_le_one⟩ : Anchor.Cell) := by
  subst o u
  simp [EndpointMode.clip,EndpointMode.cell,Nat.mod_eq_of_lt hj]

theorem rule_bounds (hg : G.Realized R) (ht : ∀ t, D.T G.h.val t = t)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hd : G.d.val/2 < m) :
    let A := G.sketch D α
    let p := G.offsets D α s
    (EndpointMode.coded (rule D α s)).bounds M G.h.val (G.view D M) =
      (⟨((A.lo+p.1:ℕ):ℝ),1,zero_le_one⟩,⟨((A.lo+p.2:ℕ):ℝ),1,zero_le_one⟩) := by
  obtain ⟨hl,hr⟩ := G.offset_fit D α s M R hg ht hn hu hd
  have he := (G.mesh_fit D M R hg ht hn hu hd).1
  have ho := G.origin_view D α M ht
  have hrule := G.rule_view D α s M R hg ht hn hu hd
  dsimp only at hrule
  simp only [EndpointMode.bounds,EndpointMode.adapt,EndpointMode.replace,hrule]
  exact Prod.ext (clipped_cell M _ ho he hl) (clipped_cell M _ ho he hr)

theorem rule_certified (hg : G.Realized R) (ht : ∀ t, D.T G.h.val t = t)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hd : G.d.val/2 < m) (t : ℕ) :
    let b := (EndpointMode.coded (rule D α s)).bounds M G.h.val (G.view D M)
    Anchor.Certified (D.T G.h.val) b.1 b.2 t ↔
      (G.sketch D α).admit ((G.sketch D α).estimate s G.coverLower)
        ((G.sketch D α).estimate s G.coverUpper) t := by
  dsimp only
  rw [G.rule_bounds D α s M R hg ht hn hu hd,← Incidences.offsets_iff]
  simp only [Anchor.Certified,ht,Nat.cast_succ,add_le_add_iff_right,
    Nat.cast_le,Nat.cast_lt,offsets]

end Site

end
end IntervalSums.TurnRead.Physical.Direct.Site

