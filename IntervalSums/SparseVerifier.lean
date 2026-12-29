/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StableSearch
public import IntervalSums.CrossBudget
public import IntervalSums.StableSlots
public import IntervalSums.VerifiedEstimate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying a full transcript against smaller probe budgets

The check at a pivot needs just its own stable probe entries. The
budget and the selected pivots may vary from one verifier to the next.
Only the shared part of the pivot path has to agree with the source.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Adaptive Comparison.Batch Flow.Transcript
noncomputable section

variable {z : ℕ → ℝ} {a D d f U : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    {I : Type} [Fintype I] (α r : I → ℝ) (t : Seed U hU) (y : Answers a U)

def sourcePolicy := policy α r a D d f c univ (W.full hz)

def sourceEntry :=
  Stable.extend (Padding.strip (W.padded hz α r t y))

theorem sourceEntry_eq (i : Fin (perfect a).size) (j : ℕ) (u : Slot (steps U)) :
    W.sourceEntry hz α r t y ((i,j),u) =
      CrossBudget.entry t (full_scale a) (full_cap a) (W.sourcePolicy hz α r) y i j u := by
  rfl

/-- At each pivot, use a verifier with any valid local search budget.
The policy off the retained path need not be the source policy. -/
def SparseChecks : Prop :=
  Padding.valid 0 (W.padded hz α r t y) ∧
  ∀ i : Fin (perfect a).size, ∃ (s b : ℕ)
    (F : Scale (perfect a) (perfect a).size a b s)
    (K : Finset (Fin (perfect a).size)) (hk : K.card ≤ s)
    (q : Fin (perfect a).size → Rule d)
    (w : Replies (perfect a).size (walks s b) U),
    i ∈ (perfect a).kept K ∧
    CrossBudget.Compatible (perfect a) {i} {i} (W.sourcePolicy hz α r) q y w ∧
    ∀ j u p v, CrossBudget.entry t F hk q w i j u = some (p,v) →
      v = truthful t ((W.retained hz K i).readRaw c d (z ((perfect a).orderAt 0 i))) p

theorem sparse_reply (H : W.SparseChecks hz α r t y) : y = W.reply hz α r t := by
  apply (W.reply_iff hz α r t y).mpr
  apply (W.checks_iff hz α r t y).mpr
  refine ⟨H.1,?_⟩
  rintro ⟨⟨i,j⟩,u⟩ p v hv
  obtain ⟨s,b,F,K,hk,q,w,hi,hpath,check⟩ := H.2 i
  have full := (perfect a).subset_kept univ (mem_univ i)
  have he := (CrossBudget.one_path t (full_scale a) F (full_cap a) hk full hi hpath).2
  have he' : CrossBudget.entry t F hk q w i j.val u = some (p,v) := by
    rw [← he, ← W.sourceEntry_eq hz α r t y]
    exact (Stable.extend_address (Padding.strip (W.padded hz α r t y)) ((i,j),u)).trans hv
  rw [W.read_raw hz hi] at check
  exact check j.val u p v he'

theorem sparse_local (H : W.SparseChecks hz α r t y) : W.LocalChecks hz α r t y :=
  (W.localChecks_iff hz α r t y).mpr (W.sparse_reply hz α r t y H)

def singlePolicy (i : Fin (perfect a).size) :=
  policy α r a D d f c {i} ((profile a D d f c).forget (admitPaths a D d f c)
    (subset_univ {i}) (W.full hz))

theorem single_agree (i : Fin (perfect a).size) (j : Fin (perfect a).size)
    (hj : j ∈ (perfect a).kept {i}) :
    W.sourcePolicy hz α r j = W.singlePolicy hz α r i j :=
  let G := profile a D d f c
  congrArg (G.rule (G.charges α r) (fun _ => r))
    (G.name_forget (admitPaths a D d f c) (subset_univ {i}) (W.full hz) j hj)

theorem one_mark_scale (a : ℕ) : Scale (perfect a) (perfect a).size a a 1 :=
  ⟨(perfect_height a).le,(full_scale a).span,by decide,by simp⟩

/-- A single mark and its ancestors always suffice at its own verifier. -/
theorem single_visible (i : Fin (perfect a).size) :
    Stable.restrict {(i : Fin (perfect a).size)} (W.sourceEntry hz α r t y) ∈
      Stable.visible (perfect a) 1 a U {i} ∧
    proxy (perfect a) (W.singlePolicy hz α r i) t (perfect a).size
      (CrossBudget.resize (walks 1 a) y) i = W.decoded hz α r t y i := by
  have he := CrossBudget.resize_visible t (one_mark_scale a) (full_scale a)
    (K := {i}) (by simp) (full_cap a) (subset_univ {i})
    (fun j hj => (W.single_agree hz α r i j hj).symm) y
  exact ⟨he.1,he.2 i ((perfect a).subset_kept {i} (mem_singleton_self _))⟩

theorem sparse_iff : W.SparseChecks hz α r t y ↔ y = W.reply hz α r t := by
  refine ⟨W.sparse_reply hz α r t y,?_⟩
  intro he
  have H := (W.checks_iff hz α r t y).mp ((W.reply_iff hz α r t y).mp he)
  refine ⟨H.1,?_⟩
  intro i
  have hi := (perfect a).subset_kept {i} (mem_singleton_self i)
  have hc : CrossBudget.Compatible (perfect a) {i} {i} (W.sourcePolicy hz α r)
      (W.singlePolicy hz α r i) y (CrossBudget.resize (walks 1 a) y) := by
    refine ⟨fun j hj _ => W.single_agree hz α r i j hj,?_⟩
    exact fun j _ _ r v e u => (CrossBudget.resize_eq y j v r e.symm u).symm
  have hk : ({i} : Finset (Fin (perfect a).size)).card ≤ 1 := by simp
  refine ⟨1,a,one_mark_scale a,{i},hk,_,_,hi,hc,?_⟩
  intro j u p v hv
  have hf := (perfect a).subset_kept univ (mem_univ i)
  have ha := (CrossBudget.one_path t (full_scale a) (one_mark_scale a)
    (full_cap a) hk hf hi hc).2
  rw [← ha,← W.sourceEntry_eq hz α r t y] at hv
  rw [W.read_raw hz hi]
  unfold sourceEntry Stable.extend at hv
  split at hv
  · rename_i h
    exact H.2 ((i,⟨j,h⟩),u) p v hv
  contradiction

end
end IntervalSums.Anchor.Subdivision.Witness
