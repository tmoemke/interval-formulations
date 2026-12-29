/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DecoratedCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading other prices on the same labeled derivation

Feasibility of a decorated tuple only uses root, leaf and node tests.
Replacing the price therefore preserves every label and ordinary choice.
The same derivation can be evaluated separately at all requested prices.
-/

namespace IntervalSums.Decorated
noncomputable section
variable {n H D : ℕ} {A S I Z B : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

theorem total_base (z : Flow.Tree (Tuple P X δ H D W))
    (f : Ordinary.Tuple P X δ H D → ℝ) :
    z.total (fun t => f (base t)) = (forget z).total f := by
  induction z <;> simp only [Flow.Tree.total,forget, *]

theorem total_indicator (z : Flow.Tree (Tuple P X δ H D W)) (ia : Fin n × A) :
    z.total (fun t => Ordinary.indicator ia (base t)) =
      (forget z).total (Ordinary.indicator ia) :=
  total_base z (Ordinary.indicator ia)

theorem indicators {z : Flow.Tree (Tuple P X δ H D W)} {x : Word n A}
    (hc : ∀ f, (forget z).total (Ordinary.emit f) = ∑ i, f i (x i)) (ia : Fin n × A) :
    z.total (fun t => Ordinary.indicator ia (base t)) = letters x ia :=
  (total_indicator z ia).trans (Ordinary.indicators hc ia)

variable (price' : ℕ → ℕ → ℕ → B → ℝ)

/-- The observation is zero in the interior of a zero-arc path. -/
def observe (t : Tuple P X δ H D W) : ℝ :=
  match (src t).2 with
  | none => 0
  | some b => price' (src t).1.level.val (src t).1.lo.val ((src t).1.hi.val+1) b

theorem Extra.reprice {s : Ordinary.State n H D S} {m : Ordinary.Move n A}
    {k : Flow.Branch (Ordinary.State n H D S)} {b p q : Option B}
    (h : Extra W s m k b p q) : Extra {W with price := price'} s m k b p q := by
  cases h with
  | stop ok => exact .stop (by cases b <;> exact ok)
  | step ok => exact .step (by cases b <;> exact ok)
  | left ok => exact .left ok
  | right ok => exact .right ok
  | split ok => exact .split ok

def repriceTuple (t : Tuple P X δ H D W) : Tuple P X δ H D {W with price := price'} :=
  ⟨t.val,t.property.reprice price'⟩

def reprice : Flow.Tree (Tuple P X δ H D W) →
    Flow.Tree (Tuple P X δ H D {W with price := price'})
  | .leaf t => .leaf (repriceTuple price' t)
  | .unary t x => .unary (repriceTuple price' t) (reprice x)
  | .split t x y => .split (repriceTuple price' t) (reprice x) (reprice y)

theorem reprice_valid {s : State n H D S B} {z : Flow.Tree (Tuple P X δ H D W)}
    (hz : (grammar P X δ H D W).Valid s z) :
    (grammar P X δ H D {W with price := price'}).Valid s (reprice price' z) := by
  induction hz with
  | leaf t he => exact .leaf (repriceTuple price' t) he
  | unary t he _ ih => exact .unary (repriceTuple price' t) he ih
  | split t he _ _ ih ih' => exact .split (repriceTuple price' t) he ih ih'

theorem reprice_accepted {z : Flow.Tree (Tuple P X δ H D W)}
    (hz : (grammar P X δ H D W).Accepted z) :
    (grammar P X δ H D {W with price := price'}).Accepted (reprice price' z) := by
  have hv := reprice_valid price' hz.2
  rw [Flow.System.Accepted,hv.top]
  exact ⟨hz.1,hv⟩

theorem forget_reprice (z : Flow.Tree (Tuple P X δ H D W)) :
    forget (reprice price' z) = forget z := by
  induction z <;> simp only [forget,reprice, *] <;> rfl

theorem price_repriceTuple (t : Tuple P X δ H D W) :
    price (repriceTuple price' t) = observe price' t := by
  change Rules.charge {W with price := price'} (src t).1 (src t).2 = _
  unfold observe
  cases (src t).2 <;> rfl

theorem total_reprice (z : Flow.Tree (Tuple P X δ H D W)) :
    (reprice price' z).total price = z.total (observe price') := by
  induction z <;> simp only [reprice,Flow.Tree.total,price_repriceTuple, *]

/-- Every observation uses the labels of the given tree, including
the incoming root label. No new derivation choices are made. -/
theorem observe_annotated {z : Flow.Tree (Tuple P X δ H D W)}
    (hz : (grammar P X δ H D W).Accepted z) {b : B}
    (hb : (src z.top).2 = some b) :
    Rules.Annotated {W with price := price'} (Ordinary.erase (forget z))
      (H+1) 0 (n+1) (some b) (z.total (observe price')) := by
  have hr := read (reprice_valid price' hz.2)
  obtain ⟨⟨hh,hl,hu,_⟩,_⟩ := hz.1
  change ((grammar P X δ H D W).src z.top).2 = some b at hb
  rwa [forget_reprice,total_reprice,hb,Rules.Shows,hh,hl,hu,Fin.val_zero,Fin.val_last] at hr

theorem observe_accepts {z : Flow.Tree (Tuple P X δ H D W)}
    (hz : (grammar P X δ H D W).Accepted z) :
    Rules.Accepts {W with price := price'} (Ordinary.erase (forget z)) n H
      (z.total (observe price')) := by
  obtain ⟨b,hb,hroot⟩ := hz.1.2
  exact ⟨b,hroot,observe_annotated price' hz hb⟩

end
end IntervalSums.Decorated
