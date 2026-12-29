/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleRun

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness along a branch of the adaptive recursion

History records the exact loads only in the proof. Its last index is
the proposition that all profiles passed so far have satisfied their
caps. The accumulator reports this fact without reading any certificate.
-/
namespace IntervalSums.AdaptiveScale

inductive History (L δ B : ℚ) (W : ℕ) :
    List Command → {n : ℕ} → ℚ → Profile n → (Fin n → ℚ) → Prop → Prop
  | start {n} {s : ℚ} (hs : 0 < s) :
      History L δ B W [] s (.empty n) (fun _ => 0) True
  | same {n m a : ℕ} {s : ℚ} {x : Profile n} {u : Fin n → ℚ}
      {l : List Command} {ok : Prop} (prev : History L δ B W l s x u ok)
      (hi : a + m ≤ n) (inc : Increment) :
      History L δ B W (l ++ [⟨n,a,m,false,L,δ,s,s,inc⟩]) s
        (x.restrict (interval a hi)) (u ∘ interval a hi) ok
  | rise {n m a : ℕ} {s t : ℚ} {x : Profile n} {u : Fin n → ℚ}
      {l : List Command} {ok : Prop} (prev : History L δ B W l s x u ok)
      (hi : a + m ≤ n) (ht : 2*s ≤ t) (r : Reports m W) (d : Extra ℚ m)
      (inc : Increment) (ha : inc.agrees r d) :
      History L δ B W (l ++ [⟨n,a,m,true,L,δ,s,t,inc⟩]) t
        (change L δ s t (x.restrict (interval a hi)) r d)
        (charge L s (u ∘ interval a hi) r d)
        (ok ∧ Fits δ t B (change L δ s t (x.restrict (interval a hi)) r d))

namespace History

variable {n W : ℕ} {L δ B s : ℚ} {l : List Command} {ok : Prop}
    {x : Profile n} {u : Fin n → ℚ}

theorem branch (h : History L δ B W l s x u ok) :
    Branch L δ W s x u := by
  induction h with
  | start hs => exact .start hs
  | same _ hi _ ih => exact ih.restrict _ (interval_mono _ hi)
  | rise _ hi ht r d _ _ ih => exact (ih.restrict _ (interval_mono _ hi)).step ht r d

private theorem flag (a : Acc) (v : Command) :
    (a.act v).bad = false ↔ a.bad = false ∧ v.reject a.code = false := by
  cases h : a.bad <;> simp [Acc.act,h]

theorem correct (h : History L δ B W l s x u ok) (hl : 0 < L)
    (hd : 0 < δ) (hB : 0 ≤ B) :
    let a := Acc.run ⌊B/δ⌋₊ l
    (a.bad = false ↔ ok) ∧ (ok → a.code.represents ⌊B/δ⌋₊ x) := by
  induction h with
  | start _ => exact ⟨iff_true_intro rfl,fun _ => zero_correct _ _⟩
  | @same n m a s x u l ok prev hi inc ih =>
    let op := Command.mk n a m false L δ s s inc
    have H (ho : ok) := Command.same (op := op) (B := B) hi prev.branch (ih.2 ho) rfl
    rw [Acc.snoc]
    exact ⟨(flag _ op).trans
      ⟨fun q => ih.1.mp q.1,fun ho => ⟨ih.1.mpr ho,(H ho).2.1⟩⟩,fun ho => (H ho).2.2⟩
  | @rise n m a s t x u l ok prev hi ht r d inc ha ih =>
    let op := Command.mk n a m true L δ s t inc
    have H (ho : ok) := Command.next (op := op) (B := B) hi prev.branch (ih.2 ho)
      rfl hl hd ht hB r d ha
    rw [Acc.snoc]
    refine ⟨(flag _ op).trans ⟨?_,?_⟩,?_⟩
    · rintro ⟨he,hf⟩
      have ho := ih.1.mp he
      exact ⟨ho,(H ho).2.1.mp hf⟩
    · rintro ⟨ho,hf⟩
      exact ⟨ih.1.mpr ho,(H ho).2.1.mpr hf⟩
    · rintro ⟨ho,hf⟩
      exact (H ho).2.2 ((H ho).2.1.mpr hf)

end History
end IntervalSums.AdaptiveScale

