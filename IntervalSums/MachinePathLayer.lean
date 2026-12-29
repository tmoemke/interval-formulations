/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathRow
public import IntervalSums.MachineGramBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Table references for a layer of the signed longest-path recursion

One ordered row lists the permitted successor edges of a vertex.
A transition includes a literal rational weight and references to
the two fields of a successor. Only these references and literals
occur on the command stream. The machine fetches the actual scores
and witnesses from the previous table.
-/
namespace IntervalSums.Machine.Path.Layer
open SumProgram Script
open Enumerate (Input)
local infixl:60 " ⋄ " => SumProgram.seq

variable {G : Type} (o : Input G)

def order : Input (G × Bool) where
  data := o.data ×ˢ [false,true]
  nodup := o.nodup.product (by decide)
  complete i := List.mem_product.mpr ⟨o.complete _, by cases i.2 <;> simp⟩

theorem order_length : (order o).data.length = o.data.length*2 := by
  rw [order,List.length_product]
  rfl

def read (f : G → Cell) (i : G × Bool) := if i.2 then score (f i.1) else key (f i.1)
def table (f : G → Cell) := entries (o.data.map f)

theorem data_eq (f : G → Cell) : data (order o) (read f) = table o f := by
  unfold data order table
  dsimp only
  generalize o.data = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show (x::xs) ×ˢ [false,true] = (x,false)::(x,true)::(xs ×ˢ [false,true]) from rfl]
    simp only [List.map_cons, Lookup.cells,List.flatMap_cons,entries] at ih ⊢
    rw [ih,record,List.append_assoc]
    rfl
variable [DecidableEq G] (w : G → Rat) (f : G → Cell)

def atEdge (e : G) : Term :=
  ⟨f e,o.data.length+1,o.data.idxOf e,w e⟩

def rowBest (es : List G) := best (es.map (atEdge o w f))

def command (e : G) : Code (G × Bool) :=
  let k := [Sum.inr (e,false)]
  let v := [Sum.inr (e,true)]
  let d := emit (ratField (w e))
  emit [true] ++ k ++ d ++ v ++ k ++ emit (ratField (o.data.length+1 : Nat)) ++
    emit (ratField (o.data.idxOf e)) ++ d ++ v

def block (es : List G) : Code (G × Bool) :=
  emit (record none) ++ es.flatMap (command o w) ++ emit [false]

def code (rows : List (List G)) := rows.flatMap (block o w)

theorem command_eq (e : G) (xs : Tape) :
    render (read f) (command o w e) ++ xs = true :: fields (atEdge o w f e) xs := by
  simp only [command,render_append,render_emit,render_ref]
  simp only [read,atEdge,fields,payload,
    List.append_assoc,List.singleton_append,Bool.false_eq_true,↓reduceIte]
  rfl

theorem body_eq (es : List G) :
    render (read f) (es.flatMap (command o w)) ++ [false] = body (es.map (atEdge o w f)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,render_append,List.append_assoc,ih,command_eq]
    rfl

theorem block_eq (es : List G) :
    render (read f) (block o w es) = input (es.map (atEdge o w f)) := by
  rw [block,render_append,render_append,render_emit,render_emit,List.append_assoc,body_eq]
  rfl

theorem code_eq (rows : List (List G)) :
    render (read f) (code o w rows) =
      (rows.map (fun es => es.map (atEdge o w f))).flatMap input := by
  simp only [code,render_flatMap,block_eq,List.flatMap_map]

def instructions (rows : List (List G)) := preamble (order o) (code o w rows)
def execute := Load.program ⋄ Gather.program ⋄ program

def time (s m b : Nat) :=
  let l := m*(2*s)
  2*(2*b+1+l) + 1 + Gather.cost b l + 1 + stackTime s m m

omit [DecidableEq G] in
theorem table_length {s : Nat} (h : ∀ e, Fits s (f e)) :
    (table o f).length ≤ o.data.length * (2*s) := by
  have he := length_entries (s := s) (o.data.map f) (by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact h e)
  rw [List.length_map] at he
  exact he

def ReadyLayer (s m : Nat) (rows : List (List G)) :=
  rows.length ≤ m ∧ ∀ es ∈ rows, es.length ≤ m ∧ Ready s (es.map (atEdge o w f))

theorem run {s m b : Nat} (rows : List (List G)) (hs : 7 ≤ s)
    (ht : ReadyLayer o w f s m rows) (hf : ∀ e, Fits s (f e))
    (hm : o.data.length ≤ m) (hb : (bits (order o) (code o w rows)).length ≤ b) :
    Runs execute (time s m b) (instructions o w rows ++ table o f) []
      (entries (rows.map (rowBest o w f))) [] := by
  let z := code o w rows
  let ts := rows.map fun es => es.map (atEdge o w f)
  have he := (fetch (order o) z (read f)).1
  dsimp only [z] at he
  rw [data_eq,code_eq] at he
  have hp := Path.run (s := s) (k := m) (m := m) ts hs (by
    rw [List.length_map]; exact ht.1) (by
    intro t ht'
    obtain ⟨es,he,rfl⟩ := List.mem_map.mp ht'
    rw [List.length_map]
    exact ⟨(ht.2 _ he).2,(ht.2 _ he).1⟩)
  have eq : ts.map best = rows.map (rowBest o w f) := by
    simp only [ts,List.map_map]; rfl
  rw [eq] at hp
  rw [instructions,load]
  apply (((Load.run _ _).seq he).seq hp).mono
  have hl := (table_length o f hf).trans (Nat.mul_le_mul_right _ hm)
  have := Nat.mul_le_mul hb (show 3*(table o f).length+3 ≤ 3*(m*(2*s))+3 by omega)
  rw [Load.length_input]
  simp only [time,Gather.cost]
  omega

def budget (s m : Nat) := m*(15+m*(8*s+1))*(m*2+2)

theorem input_bound {s : Nat} (ts : List Term) (h : Ready s ts) :
    (input ts).length ≤ 15 + ts.length*(8*s+1) := by
  have he : (body ts).length ≤ 1 + ts.length*(8*s+1) := by
    induction ts with
    | nil => simp [body,row]
    | cons t ts ih =>
      obtain ⟨⟨⟨_,_⟩,_,_,_⟩,_⟩ := h _ List.mem_cons_self
      specialize ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
      unfold body at *
      simp only [row,fields,payload,List.length_cons,List.length_append,Nat.succ_mul ts.length]
      omega
  rw [input,List.length_append,show (record none).length = 14 from rfl]
  omega

theorem code_bound {s m : Nat} (rows : List (List G))
    (ht : ReadyLayer o w f s m rows) (hm : o.data.length ≤ m) :
    (bits (order o) (code o w rows)).length ≤ budget s m := by
  have h := bits_le (order o) (code o w rows) (read f)
  rw [order_length,code_eq,List.flatMap_map] at h
  refine h.trans (Nat.mul_le_mul ?_ (by omega))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ ht.1)
  have he := ht.2
  clear h ht
  induction rows with
  | nil => simp
  | cons es rows ih =>
    obtain ⟨hk,hr⟩ := he _ List.mem_cons_self
    specialize ih (fun u hu => he _ (List.mem_cons_of_mem _ hu))
    have hg := input_bound _ hr
    rw [List.length_map] at hg
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := Nat.mul_le_mul_right (8*s+1) hk
    omega

theorem prepare {s m : Nat} (rows : List (List G)) (hs : 7 ≤ s)
    (ht : ReadyLayer o w f s m rows) (hf : ∀ e, Fits s (f e)) (hm : o.data.length ≤ m) :
    let cmd := instructions o w rows
    let out := entries (rows.map (rowBest o w f))
    cmd.length ≤ 2*budget s m+1 ∧ out.length ≤ m*(2*s) ∧
      Runs execute (time s m (budget s m)) (cmd ++ table o f) [] out [] := by
  have hb := code_bound o w f rows ht hm
  refine ⟨?_,?_,run o w f rows hs ht hf hm hb⟩
  · simp only [instructions,preamble,Frame.length_encode,List.length_nil]
    omega
  · refine (length_entries (s := s) _ ?_).trans (Nat.mul_le_mul_right _ (by
      rw [List.length_map]; exact ht.1))
    intro a ha
    obtain ⟨es,hmem,rfl⟩ := List.mem_map.mp ha
    exact fold_fits (none_fits hs) (ht.2 _ hmem).2

end IntervalSums.Machine.Path.Layer
