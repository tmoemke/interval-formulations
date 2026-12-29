/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleReady

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Dependent state lists for sums of readers -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T J : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → J i → Tape} {js : (i : ι) → Input (J i)}
    {Q : (i : ι) → J i → Type}
    {A : (i : ι) → ∀ j, Automaton (T i) (Q i j)}
    {qs : (z : Sigma J) → Input (Q z.1 z.2)}
    {g : (z : Sigma J) → Q z.1 z.2 → Tape}

abbrev SumLocal (R : ι → ℕ) (x : ι → Tape) (e : (i : ι) → T i → Tape)
    (f : (i : ι) → J i → Tape) (A : (i : ι) → ∀ j, Automaton (T i) (Q i j))
    (qs : (z : Sigma J) → Input (Q z.1 z.2)) (g : (z : Sigma J) → Q z.1 z.2 → Tape) :=
  Fixed (fun z : Sigma J => R z.1) (fun z => Frame.encode (f z.1 z.2) (x z.1))
    (fun z => e z.1) (fun z => A z.1 z.2) qs g

def sigmaKey {U : Type} {V : U → Type} (f : U → Tape) (g : ∀ j, V j → Tape)
    (v : Sigma V) := Frame.encode (f v.1) (g v.1 v.2)

theorem sigma_inj {U : Type} {V : U → Type} {f : U → Tape} {g : ∀ j, V j → Tape}
    (hf : Function.Injective f) (hg : ∀ j, Function.Injective (g j)) :
    Function.Injective (sigmaKey f g) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  obtain ⟨e,q⟩ := ReaderData.frame_inj h
  have eq : a = b := hf e
  subst b
  exact congrArg (Sigma.mk a) (hg a q)

def sumName (f : (i : ι) → J i → Tape) (g : (z : Sigma J) → Q z.1 z.2 → Tape)
    (i : ι) := sigmaKey (f i) (fun j => g ⟨i,j⟩)

theorem sum_states (h : SumLocal R x e f A qs g)
    (hj : PT R x (fun i => table (f i) (js i).data)) :
    PT R x (fun i => table (sumName f g i)
      (sigmaOrder (js i) (fun j => qs ⟨i,j⟩)).data) := by
  let l := fun i => (js i).data
  let ix := fun j : StepIndex l => j.1
  let k := fun j : StepIndex l => (⟨j.1,record l j⟩ : Sigma J)
  have st := h.states.pull k
  have z := st.localInput
  have a := st.mapRows (B := fun j => Sigma (Q (ix j))) (f := fun j => sumName f g (ix j))
    (fun j v => ⟨record l j,v⟩) (z.right.left.pair z.left)
  exact hj.bindRows (f := sumName f g)
    (fun i j => (qs ⟨i,j⟩).data.map (Sigma.mk j)) a

theorem sum_cast {κ : Type} {y : κ → Tape} (ix : κ → ι)
    (u v : (i : κ) → Sigma (Q (ix i)))
    (h : PT (R ∘ ix) y (fun i => sumName f g (ix i) (u i))) (he : ∀ i, (u i).1 = (v i).1) :
    PT (R ∘ ix) y (fun i => g ⟨ix i,(v i).1⟩ ((he i) ▸ (u i).2)) := by
  unfold sumName sigmaKey at h
  apply h.right.eq
  intro i
  exact (show ∀ a b : J (ix i), ∀ e : a = b, ∀ d : Q (ix i) a,
    g ⟨ix i,a⟩ d = g ⟨ix i,b⟩ (e ▸ d) from by rintro _ _ rfl _; rfl) _ _ (he i) _

end IntervalSums.Machine.Single
