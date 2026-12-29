/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceDPTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The optimizer with a list of output identifiers as witness -/
namespace IntervalSums.ServiceDP
open CutCommonWord Machine Flow
noncomputable section

variable {S T A D : Type} {Γ : Grammar S T A}

structure Data (Γ : Grammar S T A) (D : Type) where
  binary : Binary Γ
  price : T → ℚ
  outputs : T → List D
  name : D → Tape
  distinct : Function.Injective name
  key : S → Tape
  inj : Function.Injective key
  states : Enumerate.Input S
  rules : List T
  complete : ∀ t, t ∈ rules

def ShortTrees (Γ : Grammar S T A) (m : ℕ) :=
  ∀ s ts ws, Derives Γ [.inl s] ts ws → ts.length ≤ m

namespace Data
variable (d : Data Γ D)

def program : TreeDP.Data S T where
  G := machine Γ
  eq := Classical.typeDecidableEq S
  root := fun _ => Classical.propDecidable _
  price := d.price
  message t := table d.name (d.outputs t)
  key := d.key
  inj := d.inj
  states := d.states
  rules := d.rules
  complete := d.complete

def answer := (d.program.scan d.program.ordered).answer
def input := d.program.input
def output := TreeDP.encode d.program.answerCell

theorem bounded {m : ℕ} (h : ShortTrees Γ m) : d.program.Bounded m := by
  intro s x hx
  obtain ⟨_,hd⟩ := to_word d.binary hx
  rw [← pre_length]
  exact h _ _ _ hd

theorem absent (h : d.answer = none) : ¬∃ ts ws, Accepted Γ ts ws := by
  rintro ⟨ts,ws,hd⟩
  have hh : System.Best d.price (machine Γ).Accepted d.answer := d.program.best
  rw [h] at hh
  obtain ⟨x,hx,_⟩ := to_tree d.binary hd
  exact hh ⟨x,hx⟩

theorem emitted (x : Flow.Tree T) :
    TreeDP.emit d.program.message x = table d.name ((preorder x).flatMap d.outputs) := by
  rw [← pre_emit]
  generalize preorder x = ts
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons,List.flatMap_cons,table_append,ih];rfl

theorem none_output (h : d.answer = none) : d.output = TreeDP.encode none := by
  change TreeDP.encode (TreeDP.view d.program.message d.answer) = _
  rw [h];rfl

theorem found_output {x : Flow.Tree T} {r : ℚ} (h : d.answer = some (x,r)) :
    d.output = TreeDP.encode (some (r,table d.name ((preorder x).flatMap d.outputs))) := by
  change TreeDP.encode (TreeDP.view d.program.message d.answer) = _
  rw [h,← d.emitted];rfl

theorem price_eq (φ : T → ℝ) (hp : ∀ t, (d.price t : ℝ) = φ t)
    (x : Flow.Tree T) (ws : List A) :
    Grammar.total φ (preorder x,ws) = ((x.score d.price : ℚ) : ℝ) := by
  rw [← pre_score]
  simp [Grammar.total,Rat.cast_list_sum,List.map_map,Function.comp_def,hp]

theorem maximum (φ : T → ℝ) (hp : ∀ t, (d.price t : ℝ) = φ t)
    {x : Flow.Tree T} {r : ℚ} (h : d.answer = some (x,r)) :
    ∃ ws, Accepted Γ (preorder x) ws ∧ Grammar.total φ (preorder x,ws) = r ∧
      ∀ z : Grammar.Result T A, Accepted Γ z.1 z.2 →
        Grammar.total φ z ≤ Grammar.total φ (preorder x,ws) := by
  have hh : System.Best d.price (machine Γ).Accepted d.answer := d.program.best
  rw [h] at hh
  obtain ⟨hx,he,hmax⟩ := hh
  obtain ⟨ws,ha⟩ := from_tree d.binary hx
  refine ⟨ws,ha,by rw [d.price_eq φ hp,he],?_⟩
  rintro ⟨ts,us⟩ hu
  obtain ⟨y,hy,rfl⟩ := to_tree d.binary hu
  rw [d.price_eq φ hp,d.price_eq φ hp,he]
  exact_mod_cast hmax y hy

end Data

variable {ι : Type} {R m : ι → ℕ} {x : ι → Tape} {U V E W : ι → Type}
    {G : (i : ι) → Grammar (U i) (V i) (E i)}
    {δ : (i : ι) → Data (G i) (W i)}

theorem solve_pt (h : PT R x (fun i => (δ i).input)) (hm : Bound R m)
    (hb : ∀ i, ShortTrees (G i) (m i)) : PT R x (fun i => (δ i).output) :=
  TreeDP.solve_pt (d := fun i => (δ i).program) h hm (fun i => (δ i).bounded (hb i))

end
end IntervalSums.ServiceDP
