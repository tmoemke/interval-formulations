/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsSigned
public import IntervalSums.MachineVectorBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact witnesses for an arbitrary tape enumeration of position records

Only coverage and length of the enumerated record list are relevant.
The ordering may be chosen by the machine independently of any
enumeration in the finite set library.
-/

namespace IntervalSums.Machine.VectorLP
open CutPaths CutUniform CutCounters CutLists CutStrideLists CutReflect Words

section
variable {Y C I D A : Type} {n h l K B : ℕ} [Fintype C]
    (M : CutFormulation.Instance Y C I D A n h l)

theorem trace_pass (L : List (Record (M.g n) h K × Record (M.g n) h K))
    (hK : 2^l ≤ K) (hc : ∀ r, r ∈ L) (hl : L.length = 2^B)
    (T : Tables C I) (ht : ∀ c j, T c j = L.map
      (entry (M.lev c) (fun t => 2^min t l) (M.g ∘ M.a) (M.g ∘ M.b))) :
    Function.Surjective (fun z : M.Passing B T => z.val.1) := by
  intro y
  let s := fun t => 2^(t-l)
  let cap := fun t => 2^min t l
  let E := fun c t => strideEvents M.g (M.R y c) n (s t)
  let z := fun c => exactTrace (M.g n) h K (M.lev c) cap (M.g ∘ M.a) (M.g ∘ M.b) (E c)
  have hz (c j) : z c (M.g j) ∈ T c j := by
    rw [ht]
    exact List.mem_map.mpr ⟨_,hc _,rfl⟩
  have hw (c j) : (T c j).length = 2^B := by rw [ht,List.length_map,hl]
  obtain ⟨w,he⟩ := choose_indices (z := fun c j => z c (M.g j)) hw hz n
  refine ⟨⟨(y,w),?_⟩,rfl⟩
  intro i
  unfold CutFormulation.Instance.bad tests CutRead.bad
  refine Finset.sum_eq_zero fun c _ => ?_
  have hcap (j) : (z c (M.g j)).1 i ≤ cap (M.lev c i) ∧
      (z c (M.g j)).2 i ≤ cap (M.lev c i) := ⟨decode_le ..,decode_le ..⟩
  have hg : Nondecreasing M.g := fun _ _ hab => M.hg.monotone hab
  have hfail := strideFailures (A := fun j => (z c j).1 i) (B := fun j => (z c j).2 i)
    (K := cap (M.lev c i)) hg M.hg0 (M.mono y c) (M.zero y c) (M.size y c)
    (s (M.lev c i)) (M.hab i) (M.hbn i) (fun j _ _ => hcap j)
  have herr := exactTrace_pass (M.lev c) cap (M.g ∘ M.a) (M.g ∘ M.b) (E c) i
    (M.hl c i) ((CutVector.dyadic_caps _ _).2.trans hK)
    (hg (M.hab i)) (hg (M.hbn i)) (strideEvents_bounds M.g (M.R y c) n (s (M.lev c i)))
  exact (same_errors _ _ _ _ _ _ _ (M.hab i) (M.hbn i) (he c)).trans
    (Nat.eq_zero_of_le_zero (hfail.trans_eq herr))

end


variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)

abbrev TraceRecord := Record p.u (CutDyadic.height p.u) (2^CutDyadic.resolution p.ε)

def exactTable (L : List (TraceRecord p × TraceRecord p)) : Tables C I :=
  fun c _ => L.map (entry (p.prepared.lev c) (fun t => 2^min t p.prepared.resolution)
    (p.X.g ∘ p.Z.a) (p.X.g ∘ p.Z.b))

theorem exact_spec [Fintype C] (L : List (TraceRecord p × TraceRecord p))
    (hc : ∀ r, r ∈ L) (hl : L.length = 2^(VectorBudget.uniformWidth p.u p.ε)) :
    Function.Surjective (fun z : (p.X.build p.ε).Passing (VectorBudget.uniformWidth p.u p.ε)
      (exactTable p L) => z.val.1) := by
  have hr := p.Z.represents p.X p.label p.models p.ε
  refine trace_pass (p.X.build p.ε) L (by rw [CutDyadic.resolution_eq]) hc hl _ ?_
  intro c j
  change L.map (entry ((p.Z.prepare (p.X.g n) p.ε).lev c)
    (fun t => 2^min t (p.Z.prepare (p.X.g n) p.ε).resolution)
    (p.X.g ∘ (p.Z.prepare (p.X.g n) p.ε).a) (p.X.g ∘ (p.Z.prepare (p.X.g n) p.ε).b)) = _
  rw [hr.levels,hr.res,hr.left,hr.right]
  rfl

end IntervalSums.Machine.VectorLP
