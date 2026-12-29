/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realizing the final list on the decorated grammar

A tagged state at depth at most the prescribed limit has the same
state law as before. Below that limit, and on zero-arc continuations,
only the verification record remains. This test is performed on this
computation alone. The tuple may have any number of ordinary children.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.PairAddress
open Classical Flow Flow.System Layout Draw Decorated
noncomputable section

set_option synthInstance.maxSize 2048

variable {n H D : ℕ} {A S J Z X B F : Type} {P : Instance n A S J Z}
    {Y : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {w : Tuple P Y δ H D W} {s : State n H D S B}

private theorem lower_of_tagged (h : (kids w).Has s) (hs : s.2 ≠ none) :
    (src w).1.level.val = s.1.level.val + 1 := by
  obtain ⟨⟨⟨⟨u,m,k⟩,hr⟩,f,p,r⟩,hx⟩ := w
  change Ordinary.Rule _ _ _ u m k at hr
  change Extra W u m k f p r at hx
  change (pair p r k).Has s at h
  change u.level.val = s.1.level.val + 1
  cases hr with
  | stop => exact h.elim
  | step => cases hx; cases h; exact (hs rfl).elim
  | left v he | right v he => cases h; exact he
  | split i e v z he hz =>
    rcases h with rfl|rfl
    · exact he
    · simp [he,hz]

private theorem child_port {i : Port} (hi : i ≠ .source)
    (h : (grammar P Y δ H D W).port w i = some s) : (kids w).Has s := by
  cases i with
  | source => exact (hi rfl).elim
  | left | right =>
    simp only [System.port,grammar] at h
    cases hk : kids w <;> simp [hk,Branch.Has] at h ⊢ <;> simp [h]

variable {m q t l d : ℕ} {I C : Type} (R : PairAddress P X) [Fintype Z]
    (tag : State n H D S B → F) (code : X → PairMarked X q l)

def terminalWire (h d : ℕ) (s : State n H D S B) : Law (Wire F X m q l) :=
  if s.2 ≠ none ∧ h - s.1.level.val ≤ d then R.wire h tag code s
  else Law.pure (tag s,none)

theorem terminalWire_normal (h d : ℕ) (s : State n H D S B) :
    (R.terminalWire tag code h d s (m := m)).Normal := by
  unfold terminalWire
  split
  · exact R.wire_normal _ _ _ _
  · simp [Law.Normal]

theorem terminalWire_active (h d : ℕ) (hs : s.2 ≠ none) (hd : h - s.1.level.val ≤ d) :
    R.terminalWire tag code h d s (m := m) = R.wire h tag code s := by
  rw [terminalWire,if_pos ⟨hs,hd⟩]

theorem terminalWire_child (stop : (src w).1.level.val = 0 ∨ t = d) {i : Port}
    (hi : i ≠ .source) (hu : (grammar P Y δ H D W).port w i = some s) :
    R.terminalWire tag code ((src w).1.level.val+t) d s (m := m) =
      Law.pure (tag s,none) := by
  rw [terminalWire,if_neg]
  intro he
  have hh := lower_of_tagged (child_port hi hu) he.1
  omega

variable {k r e M : ℕ} {Ω K V T : Type} {L : Layout n M k r e Ω K}
    [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ j, Nonempty (I ↪ Child q t l j)]
    (p : PairInputs L X I C q t l) (ω : Ω)
    (f : Port → F) (bound : t ≤ m)
    (pack : (Fin (slots q t l) → PairMarked X q l) → T)

/-- A terminal readout, including its whole enlarged tuple, can be
tested directly against the product law of the ordered incoming list. -/
theorem terminal_delete (s : Ordinary.State n H D S) (v : V)
    (g : Ports.Tuple V (Wire F X m q l) T → ℝ) :
    (Draw.experiment (Law.pure false) (R.solo s) q t l).avg (fun z =>
      g (PairInputs.encode (Terminal.store f (Terminal.input f bound p.u)) v
        (fun y => pack (y.source ∘ p.u.symm)) (p.truth ω z))) =
      (((R.localLaw s).map (p.code ω)).iid (Fin (slots q t l))).avg (fun y =>
        g (v,if t = 0 then (f .source,none) else Wire.send (f .source) bound y,
          (f .left,none),(f .right,none),pack y)) := by
  rw [Terminal.deletion f (Terminal.input f bound p.u) p ω (Law.pure false) (R.solo s)
      (R.solo_normal s) v (fun y => pack (y ∘ p.u.symm)) g, R.solo_iid]
  exact Wire.reorder ((R.localLaw s).map (p.code ω)) (R.law_normal _ _) p.u
    (fun y => g (v,if t = 0 then (f .source,none) else Wire.send (f .source) bound y,
      (f .left,none),(f .right,none),pack y))

omit [∀ j, Nonempty (I ↪ Child q t l j)] in
theorem terminal_source (s : Ordinary.State n H D S)
    (o : (I ⊕ C) ≃ Fin (slots q t l)) (g : Wire F X m q l → ℝ) :
    ((Terminal.store f (Terminal.input f bound o) (t := t)).report (Law.pure false)
      (R.solo s) code .source).avg g = (R.listAt (f .source) code t s (m := m)).avg g := by
  simp only [Store.report,Terminal.store,Law.map_avg,R.solo_iid,listAt,dif_pos bound]
  have hn : ((R.localLaw s).map code).Normal := R.law_normal _ _
  by_cases h : t = 0
  · simp only [Terminal.input,if_pos h,Law.pure_avg,Law.avg_const _ (Law.iid_normal _ hn)]
  rw [if_neg h]
  simp only [Terminal.input,if_neg h,Wire.listLaw,Law.map_avg]
  exact Wire.reorder _ hn o (fun y => g (Wire.send (f .source) bound y))

variable (hs : (src w).2 ≠ none) (ht : t ≤ d) (stop : (src w).1.level.val = 0 ∨ t = d)
    (htags : ∀ i u, (grammar P Y δ H D W).port w i = some u → tag u = f i)

include hs ht stop htags in
omit [∀ j, Nonempty (I ↪ Child q t l j)] in
theorem terminal_agree (o : (I ⊕ C) ≃ Fin (slots q t l))
    (i : Port) (u : State n H D S B) (hi : (grammar P Y δ H D W).port w i = some u)
    (g : Wire F X m q l → ℝ) :
    ((Terminal.store f (Terminal.input f bound o) (t := t)).report (Law.pure false)
      (R.solo (src w).1) code i).avg g =
      (R.terminalWire tag code ((src w).1.level.val+t) d u).avg g := by
  by_cases he : i = .source
  · subst i
    have hu : src w = u := Option.some.inj hi
    subst u
    rw [R.terminal_source code f bound, R.terminalWire_active _ _ _ _ hs
      (by rw [Nat.add_sub_cancel_left]; exact ht),wire,htags _ _ hi,Nat.add_sub_cancel_left]
  rw [Terminal.outgoing _ _ _ _ (R.solo_normal _) _ _ _ he,
    R.terminalWire_child tag code stop he hi,Law.pure_avg,htags _ _ hi]

variable [Fintype F]

def realizeTerminal :=
  p.realize ω (Law.pure false) (R.solo (src w).1)
    (by simp [Law.Normal]) (R.solo_normal _)
    (Terminal.store f (Terminal.input f bound p.u))
    (grammar P Y δ H D W) w (fun y => pack (y.source ∘ p.u.symm))
    (R.terminalWire tag (p.code ω) ((src w).1.level.val+t) d)
    (R.terminalWire_normal _ _ _ _)
    (R.terminal_agree tag (p.code ω) f bound hs ht stop htags p.u)

end
end IntervalSums.Upper.NamedKey.GridFit.PairAddress
