/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportPayloadPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The named graph used by the common-word construction -/
namespace IntervalSums.ReportRaw
open MixedService Machine Machine.Words CutGraph CutPaths CutLocal VectorLP
open Machine.Path.Counter Adaptive.Cap
noncomputable section
set_option maxHeartbeats 600000
variable {V G I : Type} {n B : ℕ} [Fintype I]

def product {A D : Type} (a : Enumerate.Input A) (d : Enumerate.Input D) :
    Enumerate.Input (A × D) where
  data := a.data.product d.data
  nodup := a.nodup.product d.nodup
  complete _ := List.mem_product.mpr ⟨a.complete _,d.complete _⟩

def indices (n : ℕ) : Enumerate.Input (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange _,fun _ => List.mem_finRange _⟩
def flags : Enumerate.Input Bool :=
  ⟨[false,true],by simp,fun b => by cases b <;> simp⟩
def labels (n B : ℕ) : Enumerate.Input (State Unit n B) where
  data := Enumeration.states n B singleton.data
  nodup := states_nodup singleton
  complete := Enumeration.states_complete singleton.complete

def key {n : ℕ} (a : Fin n) := ticks a.val
theorem key_inj {n : ℕ} : Function.Injective (key (n := n)) := by
  intro a b h
  exact Fin.ext (by simpa only [key,length_ticks] using congrArg List.length h)

namespace Raw
variable (p : Raw V G I n)
def vsList (B : ℕ) := product (indices (n+2)) (product (product p.vs (labels n B)) flags)
def esList (B : ℕ) := product (indices (n+1)) (order n B singleton p.gs)

def vertex (v : Vert V n B) :=
  Frame.encode (ReportRaw.key v.1) (Frame.encode (nodeName p.node singleton.data v.2.1) [v.2.2])

theorem vi : Function.Injective (p.vertex (B := B)) := by
  intro a b h
  obtain ⟨u,v⟩ := Adaptive.frame_pair h
  obtain ⟨w,z⟩ := Adaptive.frame_pair v
  exact Prod.ext (key_inj u) (Prod.ext (node_inj singleton p.ni w) (List.cons.inj z).1)

theorem ai : Function.Injective (name (B := B) p) := by
  intro a b h
  obtain ⟨u,v⟩ := Adaptive.frame_pair h
  exact Prod.ext (key_inj u) (edge_inj singleton p.ei v)

def graph (B q : ℕ) (T : Tables Unit I) : GraphBook (p.X.reports B q p.ε T) where
  vs := p.vsList B
  es := p.esList B
  vertex := p.vertex
  arc := name p
  vertex_inj := p.vi
  arc_inj := p.ai
  start v := decide (v.1.val = 0)
  final v := decide (v.1.val = n+1) && v.2.2
  start_iff v := by simp only [decide_eq_true_eq,Fin.val_zero,Fin.val_last,MixedService.Input.reports,MixedLayer.graph,Fin.ext_iff]
  final_iff v := by simp only [decide_eq_true_eq,Bool.and_eq_true,Fin.val_zero,Fin.val_last,MixedService.Input.reports,MixedLayer.graph,Fin.ext_iff]

def plan (B : ℕ) := network p.source B (fun _ _ => 0)

def usable (q : ℕ) (T : Tables Unit I) (e : Letter G n B) :=
  if q = 0 then
    if (p.plan B).plan.allow e.1 e.2 then
      decide (penalty p.source T (fun _ => 1) e.1 e.2 = 0)
    else false
  else (p.plan B).plan.allow e.1 e.2

theorem usable_iff (q : ℕ) (T : Tables Unit I) (e : Letter G n B) :
    p.usable q T e = true ↔ MixedLayer.good
      (if q = 0 then (p.X.base p.ε).passing B T else (p.X.base p.ε).expand B) e.1 e.2 := by
  have ha : (p.plan B).plan.allow e.1 e.2 = true ↔
      ((p.X.base p.ε).expand B).Usable e.1 e.2 :=
    p.source.P.checkExpansion_spec B p.source.checks e.1 e.2
  have z := zero_iff p.source B T e.1 e.2
  rw [p.accuracy] at z
  have hu : penalty p.source T (fun _ => 1) e.1 e.2 = 0 ↔
      ∀ i, failuresAt (p.X.machine p.ε) T e.1.val e.2.2.1 e.2.2.2 i = 0 := z
  unfold usable
  by_cases h : q = 0
  · rw [if_pos h,if_pos h]
    unfold Layered.Usable at ha
    split <;> simp only [decide_eq_true_eq,hu,MixedLayer.good,Base.passing] <;> tauto
  · rw [if_neg h,if_neg h]; exact ha

theorem edge_eq (q : ℕ) (T : Tables Unit I) (e : Letter G n B) :
    (p.graph B q T).edge (name p) e =
    Frame.encode (name p e)
      (Frame.encode (p.vertex (e.1.castSucc,(p.X.graph.src e.2.1,e.2.2.1),true))
        (Frame.encode (p.vertex (e.1.succ,(p.X.graph.dst e.2.1,e.2.2.2),p.usable q T e))
          (name p e))) := by
  classical
  have he := Bool.eq_iff_iff.mpr ((p.usable_iff q T e).trans decide_eq_true_iff.symm)
  rw [he]
  unfold GraphBook.edge graph MixedService.Input.reports
  split <;> rfl
end Raw
end
end IntervalSums.ReportRaw
