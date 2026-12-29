/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedSampling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Forgetting incoming labels before conditioning

Once the outgoing states and the ordinary tuple are fixed, the law of
the selector is the same at every truthful word. The unnormalized
identity is linear in tuple counts, so the signed table satisfies it
as well. Only then do we divide by the positive mass of the group.
-/
namespace IntervalSums.Signed
open Classical Finset Flow Flow.System
noncomputable section

variable {Ω T S D A : Type} [Fintype Ω] [Fintype T] [DecidableEq T] [DecidableEq D]
    (p : Ω → ℝ) (L : Ω → Law (Flow.Tree T)) (key : T → D) (b : D)

def localTotal (f : T → ℝ) (ω : Ω) :=
  (L ω).avg (Flow.Tree.total (fun t => if key t = b then f t else 0))

theorem local_eval (f : T → ℝ) :
    ∑ t with key t = b, signedTuples p L t * f t =
      eval p (localTotal L key b f) := by
  simpa only [mul_ite,mul_zero,← sum_filter] using!
    signed_total p L (fun t => if key t = b then f t else 0)

def FixedLaw (e : T → A) (R : Law A) :=
  ∀ ω f, localTotal L key b (fun t => f (e t)) ω =
    localTotal L key b (fun _ => 1) ω * R.avg f

variable {G : System S T} [Fintype S] [DecidableEq S] {ρ : S → ℝ}
    (h : G.Feasible ρ (signedTuples p L))
    {e : T → A} {R : Law A}

theorem conditional (hp : 0 < push key (signedTuples p L) b)
    (he : FixedLaw L key b e R) (f : A → ℝ) :
    (fiber h key b).avg (fun t => f (e t)) = R.avg f := by
  have ht : push key (signedTuples p L) b = eval p (localTotal L key b (fun _ => 1)) := by
    simpa only [push,mul_one] using local_eval p L key b (fun _ => 1)
  rw [fiber_avg,div_eq_iff hp.ne',local_eval,ht,mul_comm (R.avg f)]
  simp only [eval,sum_mul,mul_assoc]
  exact sum_congr rfl fun ω _ => congrArg (p ω * ·) (he ω f)

/-- Every positive group can use the copy identity. The hypothesis on
the scores concerns positive tuples with the same retained key. -/
theorem copy {I B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype B] [DecidableEq B] (J : B → Type) [∀ j, Fintype (J j)]
    [∀ j, Nonempty (I ↪ J j)] (μ : Law B) (hn : μ.Normal)
    (sel : T → (I ↪ (Σ j, J j))) (W : ℝ) (score : (Σ j, J j) → ℝ)
    (Y : T → ℝ) (hp : 0 < push key (signedTuples p L) b)
    (hl : FixedLaw L key b sel (Flow.Sample.selections J I μ))
    (hy : ∀ t, key t = b → 0 < signedTuples p L t →
      Y t = W * (μ.avg (fun j => (Law.uniform (J j)).avg (fun u => score ⟨j,u⟩)) -
        (Law.uniform I).avg (fun i => score (sel t i)))) :
    Flow.Sample.Copy (fiber h key b) Y := by
  refine Flow.Sample.Copy.transfer J μ hn sel (conditional p L key b h hp hl) W score ?_
  intro t ht
  change 0 < if key t = b then signedTuples p L t / push key (signedTuples p L) b else 0 at ht
  split at ht
  · rename_i hkey
    exact hy t hkey ((div_pos_iff_of_pos_right hp).mp ht)
  exact (lt_irrefl _ ht).elim

section Delete

variable {B I C X Z : Type} [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype Z]
    (J : B → Type) [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    [∀ j, Nonempty (I ↪ J j)] (μ : Law B)
    (sel : T → (I ↪ (Σ j, J j)))
    (v : Ω → Z → B → Law X)
    (label : Ω → Z → (I ↪ (Σ j, J j)) → ((Σ j, J j) → X) → (C → X) → Law T)
    (K : Ω → Z → ((Σ j, J j) → X) → Law D)

omit [Fintype Ω] [Fintype T] [DecidableEq T] in
theorem of_deletion (hn : μ.Normal) (hv : ∀ ω z j, (v ω z j).Normal)
    (mass : Ω → Z → ℝ)
    (occ : ∀ ω f, localTotal L key b f ω = ∑ z, mass ω z *
      (Flow.Sample.joint J μ (v ω z) (label ω z)).avg
        (fun t => if key t = b then f t else 0))
    (hd : ∀ ω z e x y (g : (I ↪ (Σ j, J j)) → D → ℝ),
      (label ω z e x y).avg (fun t => g (sel t) (key t)) = (K ω z x).avg (g e)) :
    FixedLaw L key b sel (Flow.Sample.selections J I μ) := by
  intro ω f
  rw [occ,occ,sum_mul]
  apply sum_congr rfl
  intro z _
  rw [mul_assoc]
  apply congrArg (mass ω z * ·)
  let Y := (Flow.Sample.children J (v ω z)).bind (K ω z)
  let V := Flow.Sample.selections J I μ
  have he (f : (I ↪ (Σ j, J j)) → ℝ) :
      (Flow.Sample.joint J μ (v ω z) (label ω z)).avg
          (fun t => if key t = b then f (sel t) else 0) =
        V.avg f * Y.avg (fun d => if d = b then 1 else 0) := by
    refine (Flow.Sample.joint_selection J μ (v ω z) (label ω z) hn (hv ω z)
      key sel (K ω z) (hd ω z) (fun u d => if d = b then f u else 0)).trans ?_
    change V.avg (fun u => Y.avg (fun d => if d = b then f u else 0)) = _
    have hi (u) : Y.avg (fun d => if d = b then f u else 0) =
        f u * Y.avg (fun d => if d = b then 1 else 0) := by
      rw [← Law.avg_scale]
      simp only [mul_ite,mul_one,mul_zero]
    simp_rw [hi]
    simp only [Law.avg,sum_mul,mul_assoc]
  rw [he f,he (fun _ => 1)]
  have hV : V.avg (fun _ => 1) = 1 := Flow.Sample.selections_normal J hn
  rw [hV,one_mul,mul_comm]
end Delete

end
end IntervalSums.Signed
