/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateBits
public import IntervalSums.EnumerateSolveCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational storage throughout the scan

Every lookup and the best answer on each suffix of a sorted input
use valid trees. Every successful offer is also valid, even if the
subsequent comparison discards it.
-/
namespace IntervalSums.Enumerate
open Flow

namespace Bits
variable {S T : Type} {G : System S T} {b : ℕ} {f : T → ℚ}

def entry (b : ℕ) : System.Entry T ℚ → Prop
  | none => True
  | some (_,x) => Bits b x

private theorem entry_of_best {P : Flow.Tree T → Prop} {e : System.Entry T ℚ}
    (h : System.Best f P e) (hv : ∀ t, P t → Bits b (t.score f)) : entry b e := by
  cases e with
  | none => trivial
  | some p =>
    obtain ⟨x,q⟩ := p
    obtain ⟨hx,rfl,_⟩ := h
    exact hv x hx

private theorem suffix {xs ys : List T} (hd : G.Descending ys) (hc : G.ClosedBelow ys)
    (hs : xs <:+ ys) : G.Descending xs ∧ G.ClosedBelow xs := by
  induction ys with
  | nil => simp at hs; subst xs; exact ⟨hd,hc⟩
  | cons y ys ih =>
    rcases List.suffix_cons_iff.mp hs with rfl|hs
    · exact ⟨hd,hc⟩
    exact ih (List.pairwise_cons.mp hd).2 (hc.tail hd) hs

variable [DecidableEq S] [DecidablePred G.root]
  (hv : ∀ s t, G.Valid s t → Bits b (t.score f))
  {ts : List T} (ha : ∀ t, t ∈ ts)

include ha hv

theorem suffix_storage {ys : List T} (hs : ys <:+ G.ordered ts) :
    (∀ s, entry b ((Counted.scan G f ys).read s)) ∧
      entry b (Counted.scan G f ys).answer := by
  obtain ⟨hd,hc⟩ := suffix (G.ordered_descending ts)
    (fun _ _ u _ => List.mem_mergeSort.mpr (ha u)) hs
  have hg := G.scan_good f ys hd hc
  rw [(Counted.scan_eq G f ys).1,(Counted.scan_eq G f ys).2]
  exact ⟨fun s => entry_of_best (hg.lookup s) (fun t h => hv s t h.1),
    entry_of_best hg.answer (fun t h => hv _ t h.1.2)⟩

theorem suffix_offer {t : T} {ys : List T} (hs : t :: ys <:+ G.ordered ts) :
    entry b (Counted.offer G f (Counted.scan G f ys) t).1 := by
  obtain ⟨hd,hc⟩ := suffix (G.ordered_descending ts)
    (fun _ _ u _ => List.mem_mergeSort.mpr (ha u)) hs
  have hg := G.scan_good f ys (List.pairwise_cons.mp hd).2 (hc.tail hd)
  rw [Counted.offer_eq,(Counted.scan_eq G f ys).1]
  apply entry_of_best (P := G.Extension t) (f := f)
  · apply System.offer_best
    intro s hk
    exact (hg.lookup s).congr fun x => ⟨And.left,fun hx => ⟨hx,hc.child hk hx⟩⟩
  exact fun x hx => hv _ x ((System.extension_iff G t x).mp hx).1

end Bits

attribute [local instance] stateDecEq tagDecEq sourceDecEq
variable {n H D m b : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Protocol.Tag n m)}
    [DecidableEq S] (hD : 0 < D) (s : Input S) (a : Input A)
    (judge : Test P X δ H D W) (roots : Roots P X δ H D W)
    (f : Decorated.Tuple P X δ H D W → ℚ)

local notation "sys" => Decorated.grammar P X δ H D W
local notation "budget₀" => b*((n+1)*(H+2))

theorem scan_storage (hf : ∀ t, Bits b (f t)) :
    letI : DecidablePred (sys).root := roots
    let sorted := (sys).ordered (tuples judge hD s a).entries
    ∀ ys, ys <:+ sorted →
      let tab := Counted.scan (sys) f ys
      (∀ u, Bits.entry (budget₀) (tab.read u)) ∧ Bits.entry (budget₀) tab.answer ∧
        ∀ t, t :: ys <:+ sorted → Bits.entry (budget₀) (Counted.offer (sys) f tab t).1 := by
  letI : DecidablePred (sys).root := roots
  intro _ ys hy
  have hv := @Bits.valid _ _ _ _ _ _ _ _ _ _ _ _ _ f hf
  have hg := Bits.suffix_storage (G:=sys) (f:=f) (fun _ _ h => hv h)
    (tuples judge hD s a).listed hy
  exact ⟨hg.1,hg.2,fun _ h => Bits.suffix_offer (fun _ _ hy => hv hy)
    (tuples judge hD s a).listed h⟩

end IntervalSums.Enumerate
