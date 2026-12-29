/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLayer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a fixed packed catalogue coordinate

Occurrence, short header equality, and the layer records are tested in
that order. The physical-row obligations apply only to samples consistent
with the selected tuple and short header. Invalid encodings have value zero.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical PatternRoles Signed.Gram Flow.TreeGram Labels.Multi Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P e n r d : ℕ} {Ω T Z : Type}
    (x : Ω → Flow.Tree T) (g : Ω → Prop)

def layerBits (m : ℕ) := ∑ i : Source m, slotBits i

theorem readable_entries (A : Layer m P Ω Z) (h : Layer.Readable x g A)
    (p : Records (family m) A.H n P r (Answer n m P r)) :
    Under x g (layerBits m) (fun ω =>
      Panel.truth 8 id p.1 * ∏ i, (A.atCell i).data.row ω (p.2 i)) := by
  have ht : Under x g 0 (fun _ => Panel.truth 8 id p.1) := by
    cases p.1
    · exact Under.zero
    dsimp only [Panel.truth]
    split
    · exact Under.one
    exact Under.zero
  have hp := Under.prod (x := x) (g := g) (k := slotBits)
    (a := fun i ω => (A.atCell i).data.row ω (p.2 i)) (fun i => h i _)
  exact (ht.mul hp).mono (by rw [Nat.zero_add]; exact le_rfl)

theorem readable_data (A : Layer m P Ω Z) (h : Layer.Readable x g A)
    (hg : Under x (fun _ => True) d (fun ω => if g ω then 1 else 0))
    (p : Compact (family m) A.H n P r) :
    Under x (fun _ => True) (d+layerBits m) (fun ω => (Layer.data g A n r).records ω p) := by
  by_cases he : ∃ q, write (Layer.data g A n r).key (family m) A.H q = p
  · have hh := hg.mul_if (readable_entries x g A h he.choose.val) (by
      intro ω _ hω
      by_contra hn
      simp [hn] at hω)
    apply hh.congr
    intro ω _
    unfold LocalData.records store
    rw [dif_pos he]
    rfl
  apply Under.zero.congr
  intro ω _
  unfold LocalData.records store
  rw [dif_neg he]

variable [DecidableEq T] (B : CatalogueData n m P r e Ω T)
    (v : T) (w : Context n m P r)

theorem readable_gate (hv : ∀ ω, (x ω).count v = 0 ∨ (x ω).count v = 1)
    (hw : Under x (fun ω => 0 < (x ω).count v) d
      (fun ω => if w.1 = B.choose ω v then 1 else 0)) :
    Under x (fun _ => True) (1+d) (fun ω => if B.gate x v w ω then 1 else 0) := by
  have hp : Under x (fun _ => True) 1 (fun ω => (x ω).count v) :=
    Under.mk (Automaton.occurrences v) (by simp)
      (Bits.additive fun _ => Bit.indicator _) (fun _ _ => Automaton.occurrences_value _ _)
  refine (hp.mul_if hw (fun ω _ hn => ?_)).congr (fun ω _ => ?_)
  · rw [(hv ω).resolve_left hn]
    exact zero_lt_one
  rcases hv ω with h|h <;> simp [CatalogueData.gate,h]

theorem readable_data_at (b : Fin e)
    (hr : B.raw v w b = Raw.blank)
    (h : Layer.Readable x (B.gate x v w) ((B.frame v w).atLayer b))
    (hv : ∀ ω, (x ω).count v = 0 ∨ (x ω).count v = 1)
    (hw : Under x (fun ω => 0 < (x ω).count v) d
      (fun ω => if w.1 = B.choose ω v then 1 else 0))
    (p : Compact (family m) ((B.frame v w).atLayer b).H n P r) :
    Under x (fun _ => True) (1+d+layerBits m) (fun ω => (B.data x v b w).records ω p) := by
  have he : B.data x v b w =
      Layer.data (B.gate x v w) ((B.frame v w).atLayer b) n r := by
    exact congrArg (fun a : Raw n m P r Ω =>
      { Q := a.Q, key := a.key, ord := a.ord, read := a.read, raw := a.raw,
        source := fun ω i => (((B.frame v w).atLayer b).atCell i).data.row ω,
        mass := fun ω => if B.gate x v w ω then 1 else 0,
        addr := a.addr, sorted := a.sorted, nonneg := fun _ => ite_nonneg zero_le_one le_rfl,
        pos := fun ω i => (((B.frame v w).atLayer b).atCell i).data.nonneg ω } :
        Raw n m P r Ω → LocalData n P r Ω (family m) ((B.frame v w).atLayer b).H) hr
  rw [he]
  exact readable_data x _ _ h (readable_gate x B v w hv hw) _

theorem readable_layout
    (hr : ∀ v w b, B.raw v w b = Raw.blank)
    (h : ∀ v w b, Layer.Readable x (B.gate x v w) ((B.frame v w).atLayer b))
    (hv : ∀ v ω, (x ω).count v = 0 ∨ (x ω).count v = 1)
    (hw : ∀ v (w : Context n m P r), Under x (fun ω => 0 < (x ω).count v) d
      (fun ω => if w.1 = B.choose ω v then 1 else 0))
    (p : (B.layout x).Column) :
    Under x (fun _ => True) (e*(1+d+layerBits m)) (fun ω => (B.layout x).records ω p) := by
  have hp := Under.prod (x := x) (g := fun _ => True) (k := fun _ : Fin e => 1+d+layerBits m)
    (a := fun b ω => (B.data x p.1 b (p.2 b).1).records ω (p.2 b).2)
    (fun b => readable_data_at x B _ _ b (hr _ _ b) (h _ _ b) (hv _) (hw _ _) _)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  exact hp

end
end IntervalSums.Upper.NamedKey.GridFit
