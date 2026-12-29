/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdChecks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the annotation checks

A unary child is always recorded in the first field. The geometric
side passed to the node test depends on which move made the gap.
-/
namespace IntervalSums.Machine
open Catalog Ordinary Protocol

variable {ι : Type} {R n H D m : ι → ℕ} {x y : ι → Tape}
    {A S : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {W : (i : ι) → Decorated.Rules (Tag (n i) (m i))}
    {a b c : (i : ι) → Option (Tag (n i) (m i))}

section
variable {B V A' : Type} {n' H' D' : ℕ} (W' : Decorated.Rules B)
    (s' : State n' H' D' V) (a' b' c' : Option B)

def OrdPT.allowed : Move n' A' → Flow.Branch (State n' H' D' V) → Prop
  | .stop, .leaf | .take .., .unary _ =>
    W'.entry s' a' ∧ b' = none ∧ c' = none
  | .left, .unary _ =>
    testNode W' s' (s'.hi.val+1) a' b' c' ∧ b' ≠ none ∧ c' = none
  | .right, .unary _ =>
    testNode W' s' s'.lo.val a' c' b' ∧ b' ≠ none ∧ c' = none
  | .take j _, .split .. =>
    testNode W' s' (j.val+1) a' b' c' ∧ b' ≠ none ∧ c' ≠ none
  | _, _ => False

theorem OrdPT.allowed_iff (d : Move n' A') (v : Flow.Branch (State n' H' D' V)) :
    allowed W' s' a' b' c' d v ↔ Decorated.Extra W' s' d v a' b' c' := by
  constructor
  · intro h
    cases d <;> cases v <;> try exact False.elim h
    all_goals simp only [allowed,testNode] at h
    all_goals try (obtain ⟨he,rfl,rfl⟩ := h; constructor; exact he)
    all_goals
      obtain ⟨⟨_,rfl,he⟩,hb,hc⟩ := h
      cases b' <;> cases c' <;> first | contradiction | constructor; exact he
  · intro h
    cases h with
    | stop ok | step ok => exact ⟨ok,rfl,rfl⟩
    | left ok | right ok => exact ⟨⟨_,rfl,ok⟩,by simp,rfl⟩
    | split ok => exact ⟨⟨_,rfl,ok⟩,by simp,by simp⟩
end

variable {d : (i : ι) → Move (n i) (A i)}
    {v : (i : ι) → Flow.Branch (State (n i) (H i) (D i) (S i))}

theorem OrdPT.Checks.allowed (h : Checks R x W)
    (hs : PT R x (fun i => state (e i) (s i)))
    (hd : PT R x (fun i => action (f i) (d i)))
    (hv : PT R x (fun i => branch (state (e i)) (v i)))
    (ha : PT R x (fun i => opt Catalog.tag (a i))) (hb : PT R x (fun i => opt Catalog.tag (b i)))
    (hc : PT R x (fun i => opt Catalog.tag (c i))) :
    TestsPT R x (fun i => OrdPT.allowed (W i) (s i) (a i) (b i) (c i) (d i) (v i)) := by
  have terminal := (h.entry hs ha).andBit (hb.ordNone.andBit hc.ordNone)
  have left := (h.testNode (fun i => (s i).hi.isLt) hs hs.ordHi.nextTicks ha hb hc).andBit
    (hb.ordSome.andBit hc.ordNone)
  have right := (h.testNode (fun i => Nat.le_of_lt (s i).lo.isLt) hs hs.ordLo ha hc hb).andBit
    (hb.ordSome.andBit hc.ordNone)
  apply hd.byMove
  · intro κ ix ed
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact (terminal.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
  · intro κ ix ed
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact (left.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
  · intro κ ix ed
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact (right.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
  · intro κ ix j a' ed hj ha'
    have g := ((h.pull ix).testNode (fun i => Nat.succ_le_succ (j i).isLt.le)
      (hs.pull ix) hj.nextTicks (ha.pull ix) (hb.pull ix) (hc.pull ix)).andBit
      ((hb.ordSome.pull ix).andBit (hc.ordSome.pull ix))
    apply (hv.pull ix).byBranch
    · intro κ' k ev
      exact PT.falseBit (hd.input.pull (ix ∘ k)) (fun i => by simp [ed,ev,OrdPT.allowed])
    · intro κ' k u ev hu
      exact (terminal.pull (ix ∘ k)).iffBit
        (fun i => by simp only [Function.comp_apply,ed,ev,OrdPT.allowed])
    · intro κ' k u w ev hu hw
      exact (g.pull k).iffBit
        (fun i => by simp only [ed,ev,OrdPT.allowed])

theorem PT.extra {t : (i : ι) → Enumerate.Candidate (n i) (H i) (D i) (m i) (S i) (A i)}
    (h : OrdPT.Checks R x W)
    (ht : PT R x (fun i => Catalog.candidate (e i) (f i) (t i))) :
    TestsPT R x (fun i => Decorated.Extra (W i)
      (t i).1.1 (t i).1.2.1 (t i).1.2.2 (t i).2.1 (t i).2.2.1 (t i).2.2.2) := by
  unfold candidate Catalog.base pairKey at ht
  exact (h.allowed ht.left.left ht.left.right.left ht.left.right.right
    ht.right.left ht.right.right.left ht.right.right.right).iffBit
      (fun i => OrdPT.allowed_iff ..)

namespace ScalarRaw

variable {I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

theorem legal {t : (i : ι) → Enumerate.Candidate (n i)
      (p i).cache.height (Enumerate.bits (p i).ε) (m i) (S i) (A i)}
    (h : PT R x (fun i => (p i).input)) (g : OrdPT.Checks R x W)
    (ht : PT R x (fun i => Catalog.candidate (p i).sk (p i).ak (t i))) :
    TestsPT R x (fun i => Enumerate.legal (p i).P (p i).units
      ((((p i).ε/2/8):ℚ):ℝ) (W i) (t i)) := by
  have v := PT.extra g ht
  unfold candidate pairKey at ht
  exact (ordRule h ht.left).andBit v

theorem root {v : (i : ι) → (p i).Vertex × Option (Tag (n i) (m i))}
    (h : PT R x (fun i => (p i).input)) (g : OrdPT.Checks R x W)
    (ht : PT R x (fun i => Catalog.source (p i).sk (v i))) :
    TestsPT R x (fun i => (Decorated.grammar (p i).P (p i).units
      ((((p i).ε/2/8):ℚ):ℝ) (p i).cache.height (Enumerate.bits (p i).ε) (W i)).root (v i)) := by
  unfold source pairKey at ht
  exact (ordRoot h ht.left).andBit (g.label ht.right)

end ScalarRaw
end IntervalSums.Machine
