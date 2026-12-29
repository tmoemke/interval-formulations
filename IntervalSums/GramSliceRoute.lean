/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSlice
public import IntervalSums.GramBlocks
public import IntervalSums.PacketVerifierSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Multiplicative transport to an original verifier

A routed threshold has a unique terminal. Multiplying a fixed factor
at every terminal in the subtree therefore contributes that factor
exactly once when the threshold enters. This also covers a missing
half and a leaf expanded into several zero arcs.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute

variable {n H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ}

local notation "T" => Decor P X δ H D (TurnRead.rules k)
local notation "G" => grammar P X δ H D (TurnRead.rules k)
local notation "U" => Decorated.State n H D S (Fin (2^k))

private instance pendingDec (h z e : ℕ) (b : Fin (2^k)) : Decidable (pending id h z e b) := by
  unfold pending
  infer_instance

private instance activeDec (h z : ℕ) (s : U) : Decidable (active id h z s) := by
  unfold active
  cases hs : s.2 with
  | none => exact isFalse (fun ⟨_,he,_⟩ => by cases he)
  | some b =>
    refine decidable_of_iff (pending id h z s.1.level.val b) ?_
    exact ⟨fun hp => ⟨b,rfl,hp⟩,fun ⟨_,he,hp⟩ => by cases he; exact hp⟩

private instance sourceDec (h : ℕ) (s : U) : Decidable (source h s) := by
  unfold source
  infer_instance

private instance carriesDec (h z : ℕ) (v : T) (p : System.Port) :
    Decidable (Route.carries G (active id h z) v p) := by
  unfold Route.carries
  cases (G).port v p with
  | none => exact isFalse (fun ⟨_,he,_⟩ => by cases he)
  | some s =>
    refine decidable_of_iff (active id h z s) ?_
    exact ⟨fun hp => ⟨s,rfl,hp⟩,fun ⟨_,he,hp⟩ => by cases he; exact hp⟩

private instance verifiesDec (h z : ℕ) (v : T) : Decidable (verifies id h z v) := by
  unfold verifies Route.onward
  infer_instance

def markGate (h z : ℕ) (v : T) := decide (verifies id h z v)

theorem markGate_iff (h z : ℕ) (v : T) : markGate h z v = true ↔ verifies id h z v :=
  decide_eq_true_iff

theorem turn_tracks (k : ℕ) : Tracks (TurnRead.rules k) id := by
  intro e l j u b p q hv
  exact hv

private theorem next_span {v : T} {s : U} {h : ℕ} (he : ((G).kids v).Has s)
    (hh : (src v).1.level.val ≤ h)
    (hc : ∀ u, ((G).kids v).Has u → u.1.lo.val ≤ u.1.hi.val) :
    s.1.level.val ≤ h ∧ ¬ source h s ∧
    (src v).1.lo.val ≤ s.1.lo.val ∧ s.1.hi.val ≤ (src v).1.hi.val := by
  obtain ⟨⟨⟨⟨a,o,c⟩,ht⟩,b,p,q⟩,ex⟩ := v
  change Ordinary.Rule _ _ _ a o c at ht
  change Extra _ a o c b p q at ex
  change (pair p q c).Has s at he
  change ∀ u, (pair p q c).Has u → u.1.lo.val ≤ u.1.hi.val at hc
  change a.level.val ≤ h at hh
  change _ ∧ _ ∧ a.lo.val ≤ _ ∧ _ ≤ a.hi.val
  cases ht with
  | stop => cases he
  | step i _ _ _ low =>
    cases ex
    cases he
    simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc] at *
    simp [source]
    omega
  | left v | right v =>
    cases ex
    cases he
    simp [source]
    omega
  | split i _ v w =>
    cases ex
    have hv := hc _ (.inl rfl)
    have hw := hc _ (.inr rfl)
    simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc] at *
    rcases he with he | he <;> cases he <;> simp [source] <;> omega

variable {s : Decorated.State n H D S (Fin (2^k))}
  {y : Tree (Decor P X δ H D (TurnRead.rules k))}

private theorem rect {v : T} (hy : (G).Valid s y) (ht : y.top = v) :
    ∀ u, ((G).kids v).Has u → u.1.lo.val ≤ u.1.hi.val := by
  subst v
  cases hy with
  | leaf v e =>
    intro u hu
    rw [Tree.top,e] at hu
    exact hu.elim
  | unary v e hx =>
    intro u hu
    rw [Tree.top,e] at hu
    cases hu
    exact (Ordinary.node_rectangle (forget_valid hx)).1
  | split v e hx hz =>
    intro u hu
    rw [Tree.top,e] at hu
    rcases hu with hu|hu <;> cases hu
    · exact (Ordinary.node_rectangle (forget_valid hx)).1
    · exact (Ordinary.node_rectangle (forget_valid hz)).1

theorem subtree_span (hy : (G).Valid s y) {x : Tree T} (hx : x ∈ y.subtrees) :
    s.1.lo.val ≤ (src x.top).1.lo.val ∧ (src x.top).1.hi.val ≤ s.1.hi.val := by
  induction hy with
  | leaf =>
    simp [Tree.subtrees] at hx
    subst x
    exact ⟨le_rfl,le_rfl⟩
  | @unary v u he y hv ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨le_rfl,le_rfl⟩
    have hu := (next_span (v := v) (s := u) (by rw [he]; rfl) le_rfl (rect (.unary v he hv) rfl)).2.2
    exact ⟨hu.1.trans (ih hx).1,(ih hx).2.trans hu.2⟩
  | @split v u w he y z hv hw ih jh =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨le_rfl,le_rfl⟩
    rcases List.mem_append.mp hx with hx|hx
    · have hu := (next_span (v := v) (s := u) (by rw [he]; exact Or.inl rfl) le_rfl (rect (.split v he hv hw) rfl)).2.2
      exact ⟨hu.1.trans (ih hx).1,(ih hx).2.trans hu.2⟩
    · have hu := (next_span (v := v) (s := w) (by rw [he]; exact Or.inr rfl) le_rfl (rect (.split v he hv hw) rfl)).2.2
      exact ⟨hu.1.trans (jh hx).1,(jh hx).2.trans hu.2⟩

def terminal (h z : ℕ) (f : ℕ → ℚ) (v : T) : ℚ :=
  if markGate h z v then f (cut id h z v) else 1

private theorem terminal_rule (h z : ℕ) (c : ℚ) (v : T) :
    terminal h z (fun _ => c) v *
      ((if Route.carries G (active id h z) v .left then c else 1) *
        (if Route.carries G (active id h z) v .right then c else 1)) =
      if source h (src v) ∨ active id h z (src v) then c else 1 := by
  obtain ⟨hl,hu⟩ := branching id h z (turn_tracks k) v
  have hb : Route.onward G (active id h z) v → source h (src v) ∨ active id h z (src v) :=
    fun ht => (hl ht).imp_right (by simp [Route.carries,System.port,grammar])
  by_cases ho : Route.onward G (active id h z) v
  · have hn : markGate h z v ≠ true := fun he => ((markGate_iff ..).mp he).2 ho
    rw [terminal,if_neg hn,if_pos (hb ho),one_mul]
    rcases ho with ho|ho
    · rw [if_pos ho,if_neg (hu ho),mul_one]
    rw [if_neg (fun h => hu h ho),if_pos ho,one_mul]
  · have hm : markGate h z v = true ↔ source h (src v) ∨ active id h z (src v) := by
      rw [markGate_iff,verifies,and_iff_left ho]
    rw [terminal,if_neg (fun h => ho (.inl h)),if_neg (fun h => ho (.inr h)),one_mul,mul_one]
    exact if_congr hm rfl rfl

theorem terminal_product (h z : ℕ) (c : ℚ) (hy : (G).Valid s y)
    (hh : s.1.level.val ≤ h) :
    subproduct (terminal h z (fun _ => c)) y =
      if source h s ∨ active id h z s then c else 1 := by
  induction hy with
  | leaf t he =>
    have hv := terminal_rule h z c t
    simpa only [Route.carries,System.port,he,reduceCtorEq,false_and,exists_false,
      if_false,mul_one] using! hv
  | @unary t u he x hv ih =>
    have ht := next_span (v := t) (s := u) (by rw [he]; rfl) hh (rect (.unary t he hv) rfl)
    simp only [subproduct,ih ht.1,or_iff_right ht.2.1]
    have hu := terminal_rule h z c t
    simpa only [Route.carries,System.port,he,reduceCtorEq,false_and,exists_false,
      if_false,mul_one,Option.some.injEq,exists_eq_left'] using! hu
  | @split t u v he x z' hv hw ih jh =>
    have ht := rect (.split t he hv hw) (v := t) rfl
    have hu := next_span (v := t) (s := u) (by rw [he]; exact Or.inl rfl) hh ht
    have hv := next_span (v := t) (s := v) (by rw [he]; exact Or.inr rfl) hh ht
    simp only [subproduct,ih hu.1,jh hv.1,or_iff_right hu.2.1,or_iff_right hv.2.1]
    simpa only [Route.carries,System.port,he,Option.some.injEq,exists_eq_left'] using!
      terminal_rule h z c t

theorem terminal_source (h z : ℕ) (c : ℚ) (hy : (G).Valid s y)
    (hs : source h s) : subproduct (terminal h z (fun _ => c)) y = c :=
  (terminal_product h z c hy hs.1.le).trans (if_pos (.inl hs))

end IntervalSums.Flow.TreeGram.Automaton
