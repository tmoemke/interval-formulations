/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandConditionBalance
public import IntervalSums.BandCells

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The label law above a specified verification record

The unnormalized total of this law is exactly the original entry for
the observed descriptor and probe transcript. In particular, observations
with inconsistent padding have total zero.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C I : Type} {q : I → ℕ}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {H : Finset (Fin x.size)} (L : Rows C x s b U D)
    (t : Seed U hU) (F : Scale x m a b s) (P : ∀ K, D K → Fin x.size → Rule d)
    (u : D H) (z : Replies x.size (walks s b) U)

def observe (u : D H) (z : Replies x.size (walks s b) U) : Observation H s b U D where
  test v y := if v = u then
    if y ∈ completions (viewSlots x s b U H) z then 1 else 0
    else 0
  pos _ _ := by split_ifs <;> simp
  visible := by
    intro v r y hy
    have e : y ∈ completions (viewSlots x s b U H) z ↔
        r ∈ completions (viewSlots x s b U H) z := by
      simp only [mem_completions] at hy ⊢
      exact ⟨fun h j hj => (hy j hj).symm.trans (h j hj),
        fun h j hj => (hy j hj).trans (h j hj)⟩
    simp only [e]

def observedMass (hh : H.card ≤ s) :=
  L.W.mass (Padding.pack 0 (L.entry H u) L.zero
    (record (readout t F (P H u) H hh) (viewSlots x s b U H) z))

theorem observe_total (hh : H.card ≤ s) :
    (observe (s := s) (b := b) u z).total L t F P = observedMass L t F P u z hh := by
  let S := completions (viewSlots x s b U H) z
  have he : (observe (s := s) (b := b) u z).total L t F P =
      ∑ y ∈ S, wt L t F P H u y := by
    unfold Observation.total
    rw [sum_eq_single u]
    · simp [observe,S]
    · intro v _ hv
      simp [observe,hv]
    simp
  rw [he]
  simp only [wt,dif_pos hh]
  exact restrict_mass t F L.hz (L.legal H hh u) hh hh (Subset.refl _)
    (p := P H u) (q := P H u) (fun _ _ => rfl) z

/-- For a fixed edge transcript, construct one law per incident tuple.
The laws have the prescribed joint tails and the exact observed masses.
Every function of the labels satisfies the state equation. -/
theorem Cells.transcript {Z A J S : Type} [Fintype A] [Fintype I] [Fintype J] [DecidableEq S]
    (G : Cells Z m d) (α r : Z → A → ℝ)
    (name : ∀ K, D K → Fin x.size → Z) (hv : G.Visible name s)
    (R : J → Rows C x s b U D) (hc : ∀ j, (R j).Coherent)
    (hf : ∀ j, ∀ {K J : Finset (Fin x.size)} (sub : K ⊆ J), J.card ≤ s →
      ∀ v : D J, ∀ l ∈ x.kept K, name J v l = name K ((R j).forget sub v) l)
    (T : Multi.Thresholds x.leftOf q) (hh : H.card ≤ s)
    (hcap : H.card + 2 * Fintype.card I ≤ s)
    (π : ∀ K : Finset (Fin x.size), D (H ∪ K) → D H)
    (he : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ j,
      (R j).forget (show H ⊆ H ∪ K from subset_union_left) = π K)
    (B : System S J) (i : S)
    (hb : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → Balanced R B i (H ∪ K)) :
    let E := observe (s := s) (b := b) u z
    let Q := G.rules α r name
    ∃ V : J → Law (Label q),
      (∀ j, moments (V j) = Multi.momentAt T
        (E.family (R j) t F Q (hc j) (G.local_rules α r name (R j) (hf j))
          (G.sorted α r name hv) hh)) ∧
      (∀ j, (V j).avg (fun _ => 1) = observedMass (R j) t F Q u z hh) ∧
      ∀ f : Label q → ℝ, Conserved B i (fun j => (V j).avg f) := by
  intro E Q
  have hp : ∀ j, Local (R j) Q := fun j => G.local_rules α r name (R j) (hf j)
  have hs : Sorted x m s Q := G.sorted α r name hv
  choose V hm ht using fun j => E.joint (R j) t F Q T (hc j) (hp j) hs hh hcap
  exact ⟨V,hm,fun j => (ht j).trans (observe_total (R j) t F Q u z hh),
    E.avg_balance R t F Q hc hp hs hh π T hcap he hb V hm⟩

end
end IntervalSums.Comparison.Pivot.Band
