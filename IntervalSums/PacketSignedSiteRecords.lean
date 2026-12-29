/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSites
public import IntervalSums.PacketSignedObservation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Supplemental records for each source and physical seed component

Only words realizing the site contribute. Their subdivisions have
a common physical header. Their internal pivot positions can vary.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]
open Comparison Comparison.Pivot.Band Anchor.Subdivision.Witness

variable {Ω : Type}

namespace Site
variable (G : Site n H m) (D : Heights n I H) (M : ℕ) (R : Ω → RankData n H)

abbrev Stage := Seed (U M G.d.val) (pos_U M G.d.val)
abbrev Header := (G.view D M).physical M
abbrev Support := {ω : Ω // G.Realized (R ω)}

def pair (ω : Ω) (s : PhysicalSeeds m M) : PairSample m M :=
  ⟨(R ω).block G.h.val (G.src (R ω)),(R ω).block G.h.val (G.dst (R ω)),s⟩

def actual (ω : Ω) (s : PhysicalSeeds m M) :=
  (G.pair M R ω s).origin D G.h.val G.d

theorem actual_header (ω : G.Support R) (s : PhysicalSeeds m M) :
    (G.actual D M R ω.val s).H = G.Header D M :=
  congrArg (fun v => v.physical M) (G.view_eq (R ω.val) D M ω.property).symm

def data (ω : G.Support R) : Origin.AtHeader M G.d (G.Header D M) :=
  let s : PhysicalSeeds m M := Classical.choice inferInstance
  G.actual_header D M R ω s ▸ (G.actual D M R ω.val s).chunk

private theorem rechoose {k : Fin (Full.cap m)} (A : Origin M Unit k) {H : PhysicalHeader}
    (h : A.H = H) (t : Seed (U M k.val) (pos_U M k.val)) :
    Origin.join (fun _ : Unit => (h ▸ A.chunk : Origin.AtHeader M k H)) t =
      (⟨A.H,A.z,A.g,A.W,A.hz,t⟩ : Origin M Unit k) := by
  cases h
  rfl

set_option maxHeartbeats 850000 in
theorem point (ω : G.Support R) (s : PhysicalSeeds m M) :
    (Origin.join (G.data D M R) (s G.d)).point ω = G.actual D M R ω.val s := by
  let t : PhysicalSeeds m M := Classical.choice inferInstance
  rw [Origin.point_join]
  refine Eq.trans (rechoose M (G.actual D M R ω.val t)
    (G.actual_header D M R ω t) (s G.d)) ?_
  rfl

def row (ω : Ω) (t : G.Stage M) : Origin.RawColumns G.d M (G.Header D M) → ℝ :=
  if h : G.Realized (R ω) then
    (Origin.join (G.data D M R) t).rawRecord ⟨ω,h⟩
  else fun _ => 0

end Site

abbrev SiteColumns (m M : ℕ) (D : Heights n I H) :=
  Σ G : Site n H m, G.Stage M × Origin.RawColumns G.d M (G.Header D M)

def siteRecords (m M : ℕ) (D : Heights n I H) (R : Ω → RankData n H)
    (ω : Ω) (e : SiteColumns m M D) :=
  e.1.row D M R ω e.2.1 e.2.2

theorem siteRecords_nonneg (m M : ℕ) (D : Heights n I H) (R : Ω → RankData n H)
    (ω : Ω) (e : SiteColumns m M D) : 0 ≤ siteRecords m M D R ω e := by
  unfold siteRecords Site.row
  split
  · exact Origin.rawRecord_nonneg ..
  exact le_rfl


namespace Site
variable (G : Site n H m) (D : Heights n I H) (M : ℕ) (R : Ω → RankData n H)
    [Fintype Ω] (p : Ω → ℝ)

theorem restrict_eval (f : Ω → ℝ) :
    eval p (fun ω => if G.Realized (R ω) then f ω else 0) =
      eval (fun ω : G.Support R => p ω.val) (fun ω => f ω.val) := by
  simp only [eval,mul_ite,mul_zero,← sum_filter]
  exact sum_subtype _ (p := fun ω => G.Realized (R ω)) (fun _ => by simp) _

theorem positive (hp : Positive p (siteRecords m M D R)) (t : G.Stage M) :
    Positive (fun ω : G.Support R => p ω.val) (Origin.join (G.data D M R) t).rawRecord := by
  intro e
  have he := hp ⟨G,t,e⟩
  unfold Signed.table eval at he ⊢
  rw [← Fintype.sum_subtype_add_sum_subtype (fun ω => G.Realized (R ω))] at he
  have hi (ω : G.Support R) :
      siteRecords m M D R ω.val ⟨G,t,e⟩ =
        (Origin.join (G.data D M R) t).rawRecord ω e := by
    change G.row D M R ω.val t e = _
    rw [row,dif_pos ω.property]
  have ho (ω : {ω // ¬ G.Realized (R ω)}) :
      siteRecords m M D R ω.val ⟨G,t,e⟩ = 0 := by
    change G.row D M R ω.val t e = _
    rw [row,dif_neg ω.property]
  simpa only [hi,ho,mul_zero,sum_const_zero,add_zero] using he

end Site
end
end IntervalSums.TurnRead.Physical.Direct
