/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Dispatch by the actual command bits of a first-open production -/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}
    {t : (i : ι) → Act (D i).X (D i).B}

theorem by_act (h : PT R x (fun i => (D i).input)) (a : PT R x (fun i => (D i).raw (t i)))
    (f : (i : ι) → Act (D i).X (D i).B → Tape)
    (start : ∀ {κ : Type} (ix : κ → ι) (p : (j : κ) → Pivot (D (ix j)).X (D (ix j)).B)
        (e : (j : κ) → Letter (D (ix j)).G (D (ix j)).n (D (ix j)).B),
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).input) →
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).pivot (p j)) →
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).data.letter (D (ix j)).key (e j)) →
      PT (R ∘ ix) (x ∘ ix) (fun j => f (ix j) (.inl (p j,e j))))
    (scan : ∀ {κ : Type} (ix : κ → ι) (p : (j : κ) → Pivot (D (ix j)).X (D (ix j)).B)
        (k : (j : κ) → Fin (p j).offers.length) (y : κ → Bool),
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).input) →
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).pivot (p j)) →
      PT (R ∘ ix) (x ∘ ix) (fun j => field (k j).val) →
      PT (R ∘ ix) (x ∘ ix) (fun j => [y j]) →
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).data.ask ((p j).offers.get (k j))) →
      PT (R ∘ ix) (x ∘ ix) (fun j => f (ix j) (.inr (.inl ⟨p j,k j,y j⟩))))
    (finish : ∀ {κ : Type} (ix : κ → ι) (p : (j : κ) → Pivot (D (ix j)).X (D (ix j)).B),
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).input) →
      PT (R ∘ ix) (x ∘ ix) (fun j => (D (ix j)).pivot (p j)) →
      PT (R ∘ ix) (x ∘ ix) (fun j => f (ix j) (.inr (.inr (p j))))) :
    PT R x (fun i => f i (t i)) := by
  let body := fun i => ((D i).raw (t i)).drop 3
  have tag := a.eq (z := fun i => Frame.encode [(t i).isRight] (body i))
    (by intro i; dsimp only [body]; rcases t i with ⟨p,e⟩|⟨p,k,y⟩|p <;> rfl)
  apply tag.left.split
  · let ix := fun j : {i // (t i).isRight = false} => j.val
    have ex (j : {i // (t i).isRight = false}) : ∃ p e, t (ix j) = .inl (p,e) := by
      have hh : (t (ix j)).isRight = false := j.property
      rcases hq : t (ix j) with ⟨p,e⟩|u <;> simp [hq] at *
    choose p e he using ex
    have v := (a.pull ix).eq (z := fun j => (D (ix j)).raw (.inl (p j,e j)))
      (by intro j; rw [he])
    exact (start ix p e (h.pull ix) v.right.left v.right.right).eq (by intro j; rw [he])
  · let I := {i // (t i).isRight = true}
    let ix := fun j : I => j.val
    have ex (j : I) : ∃ u, t (ix j) = .inr u := by
      have hh : (t (ix j)).isRight = true := j.property
      cases hq : t (ix j) <;> simp [hq] at *
    choose u he using ex
    have v := (a.pull ix).eq (z := fun j => Frame.encode [true]
      (Frame.encode [(u j).isRight] ((D (ix j)).raw (.inr (u j)) |>.drop 6)))
      (by intro j; rw [he]; rcases u j with ⟨p,k,y⟩|p <;> rfl)
    apply v.right.left.split
    · let J := {j : I // (u j).isRight = false}
      let iy := fun j : J => ix j.val
      have pick (j : J) : ∃ (p : Pivot (D (iy j)).X (D (iy j)).B)
          (k : Fin p.offers.length) (y : Bool), t (iy j) = .inr (.inl ⟨p,k,y⟩) := by
        have hh := j.property
        unfold iy
        rw [he]
        rcases hq : u j.val with ⟨p,k,y⟩|p
        · exact ⟨p,k,y,rfl⟩
        · simp [hq] at hh
      choose p k y eh using pick
      have b : PT (R ∘ iy) (x ∘ iy) (fun j => Frame.encode ((D (iy j)).pivot (p j))
          (Frame.encode (field (k j).val) (Frame.encode [y j]
            ((D (iy j)).data.ask ((p j).offers.get (k j)))))) :=
        ((a.pull iy).eq (z := fun j => Frame.encode [true] (Frame.encode [false]
          (Frame.encode ((D (iy j)).pivot (p j)) (Frame.encode (field (k j).val)
            (Frame.encode [y j] ((D (iy j)).data.ask ((p j).offers.get (k j))))))))
          (by intro j; rw [eh]; rfl)).right.right
      apply (scan iy p k y (h.pull iy) b.left b.right.left
        b.right.right.left b.right.right.right).eq
      intro j
      rw [eh]
    · let J := {j : I // (u j).isRight = true}
      let iy := fun j : J => ix j.val
      have pick (j : J) : ∃ p, t (iy j) = .inr (.inr p) := by
        have hh := j.property
        unfold iy
        rw [he]
        cases hq : u j.val with
        | inl a => simp [hq] at hh
        | inr p => exact ⟨p,rfl⟩
      choose p eh using pick
      have b := (a.pull iy).eq (z := fun j => Frame.encode [true] (Frame.encode [true]
        ((D (iy j)).pivot (p j)))) (by intro j; rw [eh]; rfl)
      apply (finish iy p (h.pull iy) b.right.right).eq
      intro j
      rw [eh]
end
end IntervalSums.MixedPivot.Case
