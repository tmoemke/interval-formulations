/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLayer
public import IntervalSums.CutCommonWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Layered paths as words of distinct letters

Use an arc itself together with its layer as a letter. A local validity
bit on the destination of each arc enforces the start, allowed and final
tests. Invalid arcs are dead ends, even in the last layer.
-/

namespace IntervalSums.MixedLayer
open CutCommonWord CutGraph
noncomputable section

variable {V E A : Type} {n : ℕ}

private theorem walk_empty {H : Graph V E A} {u v : V} (h : Walk H u [] v) : u = v := by
  cases h
  rfl

theorem chain_iff (H : Graph V E A) (u v : V) (z : Fin (n+1) → E) :
    Walk H u (List.ofFn z) v ↔ H.src (z 0) = u ∧ H.dst (z (Fin.last n)) = v ∧
      ∀ j : Fin n, H.dst (z j.castSucc) = H.src (z j.succ) := by
  induction n generalizing u with
  | zero =>
    rw [List.ofFn_succ,List.ofFn_zero]
    constructor
    · intro h
      cases h with
      | cons _ hn =>
        exact ⟨rfl,walk_empty hn,fun i => Fin.elim0 i⟩
    · rintro ⟨rfl,rfl,_⟩
      exact .cons _ (.nil _)
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · intro h
      cases h with
      | cons _ hn =>
        obtain ⟨ha,hb,hc⟩ := (ih _ _).mp hn
        refine ⟨rfl,hb,?_⟩
        intro j
        refine Fin.cases ha.symm ?_ j
        intro i
        exact hc i
    · rintro ⟨rfl,hb,hc⟩
      exact .cons _ (by apply (ih _ _).mpr; exact ⟨(hc 0).symm,hb,fun i => hc i.succ⟩)

abbrev Vertex (V : Type) (n : ℕ) := Fin (n+2) × V × Bool
abbrev Arc (E : Type) (n : ℕ) := Fin (n+1) × E

variable (F : Layered V E n)

def good (j : Fin (n+1)) (e : E) :=
  F.allowed j e ∧ (j = 0 → F.start e) ∧ (j = Fin.last n → F.final e)

def graph : Graph (Vertex V n) (Arc E n) (Arc E n) := by
  classical
  exact {
    src := fun e => (e.1.castSucc,F.src e.2,true)
    dst := fun e => (e.1.succ,F.dst e.2,decide (good F e.1 e.2))
    label := id
    initial := fun u => u.1 = 0
    final := fun u => u.1 = Fin.last (n+1) ∧ u.2.2 = true
  }

theorem accept_chain {m : ℕ} (f : Fin (m+1) → Arc E n) :
    Accepts (graph F) (List.ofFn f) ↔
      (f 0).1.val = 0 ∧ (f (Fin.last m)).1.val = n ∧
      (∀ j, good F (f j).1 (f j).2) ∧
      ∀ j : Fin m, (f j.castSucc).1.val + 1 = (f j.succ).1.val ∧
        F.dst (f j.castSucc).2 = F.src (f j.succ).2 := by
  classical
  unfold Accepts
  simp only [chain_iff]
  constructor
  · rintro ⟨u,v,hu,hv,rfl,rfl,hc⟩
    simp only [graph, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero,
      Fin.val_succ, Fin.val_last, Nat.succ.injEq, decide_eq_true_eq] at hu hv hc
    refine ⟨hu,hv.1,?_,fun i => ⟨(hc i).1,(hc i).2.1⟩⟩
    intro j
    refine Fin.lastCases hv.2 ?_ j
    exact fun i => (hc i).2.2
  · rintro ⟨hu,hv,hg,hc⟩
    refine ⟨_,_,?_,?_,rfl,rfl,?_⟩
    · exact Fin.ext hu
    · exact ⟨Fin.ext (congrArg Nat.succ hv),decide_eq_true (hg _)⟩
    · intro i
      exact Prod.ext (Fin.ext (hc i).1) (Prod.ext (hc i).2 (decide_eq_true (hg _)))

theorem accepts {es : List (Arc E n)} :
    Accepts (graph F) es ↔
      ∃ z, F.Legal z ∧ List.ofFn (fun j => (j,z j)) = es := by
  constructor
  · intro h
    obtain ⟨m,f,rfl⟩ : ∃ (m : ℕ) (f : Fin (m+1) → Arc E n), List.ofFn f = es := by
      cases es with
      | nil =>
        obtain ⟨u,v,hu,hv,hw⟩ := h
        have h := walk_empty hw
        subst v
        have hh : (0 : Fin (n+2)) = Fin.last (n+1) := hu.symm.trans hv.1
        have := congrArg Fin.val hh
        simp at this
      | cons e es => exact ⟨es.length,(e::es).get,List.ofFn_get _⟩
    obtain ⟨hu,hv,hg,hc⟩ := (accept_chain F f).mp h
    have idx : ∀ i, (f i).1.val = i.val := by
      intro i
      induction i using Fin.induction with
      | zero => exact hu
      | succ i ih => exact (hc i).1.symm.trans (congrArg Nat.succ ih)
    have hmn : m = n := (idx (Fin.last m)).symm.trans hv
    subst m
    refine ⟨fun i => (f i).2,⟨(hg 0).2.1 (Fin.ext hu),fun i => Eq.mp
        (congrArg (fun j => F.allowed j (f i).2) (Fin.ext (idx i))) (hg i).1,
      fun i => (hc i).2,(hg _).2.2 (Fin.ext hv)⟩,?_⟩
    congr 1
    funext j
    exact Prod.ext (Fin.ext (idx j).symm) rfl
  · rintro ⟨z,⟨hu,ha,hc,hv⟩,rfl⟩
    apply (accept_chain _ _).mpr
    exact ⟨rfl,rfl,fun j => ⟨ha j, by rintro rfl; exact hu, by rintro rfl; exact hv⟩,
      fun j => ⟨rfl,hc j⟩⟩

theorem card [Fintype V] :
    Fintype.card (Vertex V n) = (n+2) * (Fintype.card V * 2) := by
  simp [Vertex]


end
end IntervalSums.MixedLayer
