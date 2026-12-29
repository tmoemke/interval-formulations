/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridChoices

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a grid from simultaneous observations

Fix the ordinary tuple, headers and the earlier verification observations.
Vary the address lists freely. A grid can be placed in any one of the
source occurrences, even if other occurrences are observing the same
truthful marks. Its label vector is recoverable from the joint answers.
The batch weight does not depend on the draw.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Flow Labels Labels.Multi Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e : ℕ} {Ω J X I C Y : Type}
    {L : Layout n m P r e Ω J}

structure Section (L : Layout n m P r e Ω J) where
  base : J
  header : Fin e → Context n m P r
  D : ∀ b, (L.localData base b (header b)).Query

namespace Section
variable (s : Section L)

abbrev Raw (b : Fin e) := Input (L.localData s.base b (s.header b)).ord (Panel.allows 8)
abbrev At (b : Fin e) (i : Source m) := Input (s.D b i).R.ord (s.D b i).R.allows

def mass (ω : Ω) :=
  ∏ b, ((L.localData s.base b (s.header b)).mass ω * ∏ i, (s.D b i).weight ω)

variable (raw : ∀ b, Y → s.Raw b) (other : ∀ b i, Y → s.At b i)

def together (y : Y) : L.Batch where
  base := s.base
  header := s.header
  probe b := probe (s.D b) (raw b y) (fun i => other b i y)

theorem weight (ω : Ω) (y : Y) :
    (s.together raw other y).weight ω = s.mass ω := rfl

def extract (b : Fin e) (i : Source m) (y : Y)
    (z : (s.together raw other y).Answers) : Label (other b i y).q :=
  fun j => z b (.inr ⟨i,j⟩)

theorem recover (b : Fin e) (i : Source m) (ω : Ω) (y : Y) :
    s.extract raw other b i y ((s.together raw other y).answers ω) =
      (other b i y).tests.labelOf ((s.D b i).value ω) :=
  funext fun j => source_label (s.D b) (raw b y) (fun j => other b j y) ω i j

variable (b : Fin e) (i : Source m) {q t l : ℕ}
    (G : Grid (m-i.1.val/2) q l)
    (ord : ∀ j k, (perfect (m-i.1.val/2)).leftOf j k → (s.D b i).R.ord j k)
    (room : ∀ K, K.card ≤ min (q / 2^l) (capacity q t l) → (s.D b i).R.allows K)
    (cut : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots q t l))

def grid (d : Draw X I C q t l) : s.At b i where
  I := Lists q t l
  finite := inferInstance
  q _ := q / 2^l
  tests := {G.tests (cut ∘ d.addresses u) with
    ordered := fun j k hk hu => ord _ _ ((G.tests (cut ∘ d.addresses u)).ordered j k hk hu)}
  fits := fun y K h => room K (G.all_lists t (cut ∘ d.addresses u) y K h)

variable (U : ∀ b, Draw X I C q t l → s.Raw b)
    (V : ∀ b i, Draw X I C q t l → s.At b i)

def insertGrid : ∀ b i, Draw X I C q t l → s.At b i :=
  Function.update V b (Function.update (V b) i (s.grid b i G ord room cut u))

theorem inserted : s.insertGrid b i G ord room cut u V b i = s.grid b i G ord room cut u := by
  simp [insertGrid]

/-- Supply both hypotheses of the two-child count identity. All other
sources can carry their own lists and previous observations. -/
theorem wired :
    let B := s.together U (s.insertGrid b i G ord room cut u V)
    (∀ ω d, (B d).weight ω = s.mass ω) ∧
    ∃ read : ∀ d, (B d).Answers → Lists q t l → Fin (q / 2^l),
      ∀ ω d, read d ((B d).answers ω) = d.labels G ((s.D b i).value ω) cut u := by
  let W := s.insertGrid b i G ord room cut u V
  have he : W b i = s.grid b i G ord room cut u := s.inserted _ _ _ _ _ _ _ _
  refine ⟨fun _ _ => rfl,?_⟩
  have aux (w : Draw X I C q t l → s.At b i) (hw : w = s.grid b i G ord room cut u) :
      ∃ read : ∀ d, Label (w d).q → Lists q t l → Fin (q / 2^l),
        ∀ ω d, read d ((w d).tests.labelOf ((s.D b i).value ω)) =
          d.labels G ((s.D b i).value ω) cut u := by
    subst w
    exact ⟨fun _ y => y,fun _ _ => rfl⟩
  obtain ⟨f,hf⟩ := aux (W b i) he
  refine ⟨fun d z => f d (s.extract U W b i d z),fun ω d => ?_⟩
  exact (congrArg (f d) (s.recover U W b i ω d)).trans (hf ω d)

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ j, Nonempty (I ↪ Child q t l j)] (μ : Law Bool) (v : Bool → Law X)

include ord room U V in
theorem realize {T : Type} (pack : Draw.Record X I C q t l → Option T) :
    ∃ c : L.Choices T, ∀ ω f, c.test ω f = s.mass ω *
      (Draw.experiment μ v q t l).avg fun d =>
        (pack (Draw.truthful G (fun z => (s.D b i).value z) cut u ω d)).elim 0 f := by
  let B := s.together U (s.insertGrid b i G ord room cut u V)
  obtain ⟨hw,read,hr⟩ := s.wired b i G ord room cut u U V
  exact ⟨Draw.choices μ v u B read pack,Draw.test μ v G (fun z => (s.D b i).value z)
    cut u B read pack s.mass hw (fun ω _ => hr ω)⟩

end Section
end
end IntervalSums.Upper.NamedKey.GridFit
