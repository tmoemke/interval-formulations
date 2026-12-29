/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsDimensions

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Access to a decoded rank and level

The rank and level determine a row offset. Dropping that many rows
exposes the requested pair. The row reader converts the unary adjusted
exponent to a loop count and the fixed-width symbol to a canonical
binary field. This also proves that the decoded representation preserves
each entry on arbitrary candidate strings.
-/
namespace IntervalSums.Machine.Words.Access
open Fields hiding unpack
open SumProgram CutCode Dimensions

inductive State where
  | start | raw | reverse | push | mark | finish
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [start,raw,reverse,push,mark,finish]
  complete s := by cases s <;> decide
  instruction q h :=
    match q with
    | .start => h.src.map fun b => (if b then .start else .raw,⟨.pop,save b false,.stay,.stay⟩)
    | .raw =>
      match h.dst with
      | some _ => h.src.map fun b => (.raw,⟨.pop,.stay,.push b,.pop⟩)
      | none => some (.reverse,⟨.stay,.stay,.stay,.stay⟩)
    | .reverse =>
      match h.buf with
      | some b => some (.reverse,⟨.stay,.stay,.pop,.push b⟩)
      | none => some (.push,⟨.stay,.stay,.stay,.push false⟩)
    | .push =>
      match h.width with
      | some _ => some (.mark,⟨.stay,.pop,.stay,.push false⟩)
      | none => some (.finish,⟨.stay,.stay,.stay,.stay⟩)
    | .mark => some (.push,⟨.stay,.stay,.stay,.push true⟩)
    | .finish => none

def program : Prog := ⟨State,machine,start⟩

theorem start_run (d : Nat) (x t y : Tape) :
    machine.run (d+1) (.start,⟨unary d ++ x,t,[],y⟩) =
      some (.raw,⟨x,ticks d ++ t,[],y⟩) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [unary_succ,List.cons_append,ticks,List.replicate_succ',List.append_assoc,
      List.singleton_append]
    exact ih (false :: t)

theorem raw_run (s x t b : Tape) :
    machine.run (s.length+1) (.raw,⟨s ++ x,t,b,ticks s.length⟩) =
      some (.reverse,⟨x,t,s.reverse ++ b,[]⟩) := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,ticks,
      List.replicate_succ]
    exact ih (a :: b)

theorem reverse_run (s x t y : Tape) :
    machine.run (s.length+1) (.reverse,⟨x,t,s,y⟩) =
      some (.push,⟨x,t,[],false :: (s.reverse ++ y)⟩) := by
  induction s generalizing y with
  | nil => rfl
  | cons a s ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (a :: y)

theorem push_run (d : Nat) (x s y : Tape) :
    machine.run (2*d+1) (.push,⟨x,ticks d,[],Frame.encode s y⟩) =
      some (.finish,streams x (Frame.encode (ticks d ++ s) y)) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    conv => lhs; rw [ticks,List.replicate_succ,Nat.mul_succ]
    rw [ticks,List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ih (false :: s)

def rawRow (w : Nat) (r : Row) := Frame.encode (ticks r.1) (word w r.2)

theorem run (w : Nat) (r : Row) (x : Tape) :
    Runs program (3*r.1+2*w+4) (Rows.rowBits w r ++ x) (ticks w) x (rawRow w r) := by
  let s := word w r.2
  have a := start_run r.1 (s ++ x) [] (ticks w)
  rw [List.append_nil] at a
  have b := raw_run (word w r.2) x (ticks r.1) []
  rw [List.append_nil,length_word] at b
  have c := reverse_run (word w r.2).reverse x (ticks r.1) []
  rw [List.length_reverse,length_word,List.reverse_reverse,List.append_nil] at c
  have d := push_run r.1 x [] s
  rw [List.append_nil] at d
  rw [Rows.rowBits,List.append_assoc]
  have h := machine.run_append (machine.run_append (machine.run_append a b) c) d
  exact ⟨_, by show r.1+1+(w+1)+(w+1)+(2*r.1+1) ≤ _; omega, finish,h,rfl⟩

variable {ι : Type} {R w n j t : ι → Nat} {x y : ι → Tape} {r : ι → Row}
  {l : ι → List Row} {rs : ι → List (List Row)}

theorem skip_pt (ha : PT R x (fun i => Rows.rowBits (w i) (r i) ++ y i))
    (hw : PT R x (fun i => ticks (w i))) : PT R x y := by
  apply ha.binary hw (SumProgram.seq program (rev Pipe.wipe)) ((ha.output.scale 7).inc 8)
  intro i
  apply ((run (w i) (r i) (y i)).seq (Pipe.wipe_run _ _).rev).mono
  simp only [Rows.rowBits,rawRow,Frame.length_encode,length_ticks,List.length_append,
    length_unary,length_word]
  omega

theorem head_pt (ha : PT R x (fun i => Rows.rowBits (w i) (r i) ++ y i))
    (hw : PT R x (fun i => ticks (w i))) :
    PT R x (fun i => rawRow (w i) (r i)) := by
  apply ha.binary hw (SumProgram.seq (SumProgram.seq program Pipe.wipe) (rev Pipe.shift))
    ((ha.output.scale 7).inc 10)
  intro i
  apply (((run (w i) (r i) (y i)).seq (Pipe.wipe_run _ _)).seq (Pipe.send_run _).rev).mono
  simp only [Rows.rowBits,rawRow,Frame.length_encode,length_ticks,List.length_append,
    length_unary,length_word]
  omega


theorem rank_drop (w j : Nat) (l : List Row) :
    (Rows.rankBits w (l.drop j)).length ≤ (Rows.rankBits w l).length := by
  have h := congrArg (fun z => (Rows.rankBits w z).length) (List.take_append_drop j l)
  simp only [Rows.rankBits,List.flatMap_append,List.length_append] at h ⊢
  omega

theorem drop_pt (ha : PT R x (fun i => Rows.rankBits (w i) (l i)))
    (hw : PT R x (fun i => ticks (w i))) (hj : PT R x (fun i => ticks (j i)))
    (hj' : ∀ i, j i ≤ (l i).length) :
    PT R x (fun i => Rows.rankBits (w i) ((l i).drop (j i))) := by
  let s := fun i m => Frame.encode (ticks (w i)) (Rows.rankBits (w i) ((l i).drop m))
  let idx := fun v : (i : ι) × Fin (j i) => v.1
  have init : PT R x (fun i => s i 0) := by
    simpa only [s,List.drop_zero] using hw.pair ha
  have step : PT (fun v => R (idx v)) (fun v => s v.1 v.2.val)
      (fun v => s v.1 (v.2.val+1)) := by
    have hl : Short (fun v => R (idx v))
        (fun v => Rows.rankBits (w v.1) ((l v.1).drop v.2.val)) :=
      (ha.output.pull idx).mono (fun v => rank_drop _ _ _)
    have z := PT.id (Short.pair (hw.output.pull idx) hl)
    have hv (v : (i : ι) × Fin (j i)) : v.2.val < (l v.1).length :=
      Nat.lt_of_lt_of_le v.2.isLt (hj' v.1)
    have hs := z.right.eq (z := fun v => Rows.rowBits (w v.1) ((l v.1)[v.2.val]'(hv v)) ++
        Rows.rankBits (w v.1) ((l v.1).drop (v.2.val+1))) (fun v => by
          rw [List.drop_eq_getElem_cons (hv v)]; rfl)
    exact z.left.pair (skip_pt hs z.left)
  exact (hj.iter s init step).right

theorem get_pt (ha : PT R x (fun i => Rows.rankBits (w i) (l i)))
    (hw : PT R x (fun i => ticks (w i))) (hj : PT R x (fun i => ticks (j i)))
    (hr : ∀ i, (l i)[j i]? = some (r i)) :
    PT R x (fun i => rawRow (w i) (r i)) := by
  have h (i) := List.getElem?_eq_some_iff.mp (hr i)
  have tail := drop_pt ha hw hj (fun i => Nat.le_of_lt (h i).choose)
  apply head_pt (y := fun i => Rows.rankBits (w i) ((l i).drop (j i+1))) _ hw
  apply tail.eq
  intro i
  rw [List.drop_eq_getElem_cons (h i).choose,(h i).choose_spec]
  rfl

theorem bits_flat (w : Nat) (rs : List (List Row)) :
    Rows.bits w rs = Rows.rankBits w rs.flatten := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [Rows.bits,List.flatMap_cons,← Rows.bits,ih,List.flatten_cons]
    conv => rhs; rw [Rows.rankBits,List.flatMap_append]
    rfl

theorem flat_get {n j t : Nat} {rs : List (List Row)} {r : Row}
    (hn : ∀ l ∈ rs, l.length = n)
    (hr : rs[j]?.bind (fun l => l[t]?) = some r) :
    rs.flatten[j*n+t]? = some r := by
  induction rs generalizing j with
  | nil => simp at hr
  | cons l rs ih =>
    have hl := hn l List.mem_cons_self
    rw [List.flatten_cons]
    cases j with
    | zero =>
      change l[t]? = some r at hr
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).choose]
      exact hr
    | succ j =>
      rw [Nat.succ_mul,List.getElem?_append_right (by omega),hl,
        show j*n+n+t-n = j*n+t by omega]
      exact ih (fun l' h => hn l' (List.mem_cons_of_mem _ h)) hr

theorem read_pt (ha : PT R x (fun i => Rows.bits (w i) (rs i)))
    (hw : PT R x (fun i => ticks (w i))) (hn : PT R x (fun i => ticks (n i)))
    (hj : PT R x (fun i => ticks (j i))) (ht : PT R x (fun i => ticks (t i)))
    (hs : ∀ i, ∀ l ∈ rs i, l.length = n i)
    (hr : ∀ i, (rs i)[j i]?.bind (fun l => l[t i]?) = some (r i))
    (hv : ∀ i, (r i).2 < 2 ^ w i) :
    PT R x (fun i => Frame.encode (ticks (r i).1) (field (r i).2)) := by
  have h := get_pt (ha.eq (z := fun i => Rows.rankBits (w i) (rs i).flatten)
    (fun i => bits_flat _ _)) hw (tick_add (tick_mul hj hn) ht)
    (r := r) (fun i => flat_get (hs i) (hr i))
  unfold rawRow at h
  apply h.left.pair
  apply h.right.stream ⟨Binary.PackState,Binary.packer,.flip⟩ ((h.right.output.scale 3).inc 5)
  intro i
  obtain ⟨k,hk,h⟩ := Binary.pack (word (w i) (r i).2) []
  rw [List.append_nil,value_word (hv i)] at h
  exact ⟨k,hk,Binary.PackState.done,h⟩


structure Valid (w n j : Nat) (bs : List (List Row)) : Prop where
  ranks : bs.length = j
  levels : ∀ l ∈ bs, l.length = n
  symbols : ∀ l ∈ bs, ∀ r ∈ l, r.2 < 2 ^ w

theorem readRows_valid (w n d : Nat) (x : Tape) :
    let l := (readRows w n d x).1
    l.length = n ∧ ∀ r ∈ l, r.2 < 2 ^ w := by
  induction n generalizing d x with
  | zero => simp [readRows]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := ih (d + Machine.count x) ((rest x).drop w)
    simp only [readRows,List.length_cons,hl,List.mem_cons]
    refine ⟨trivial,?_⟩
    intro r h
    rcases h with h | h
    · subst r
      exact Nat.lt_of_lt_of_le (Binary.value_lt _) (Nat.pow_le_pow_right (by decide)
        (List.length_take_le _ _))
    · exact hr r h

theorem unpack_valid (w n j : Nat) (x : Tape) :
    Valid w n j (unpack w n j x).1 := by
  induction j generalizing x with
  | zero => constructor <;> simp [unpack]
  | succ j ih =>
    have u := ih (readRows w n 0 x).2
    have r := readRows_valid w n 0 x
    simp only [unpack]
    constructor
    · rw [List.length_cons,u.ranks]
    · intro l hl
      rcases List.mem_cons.mp hl with e | e
      · exact e.symm ▸ r.1
      · exact u.levels l e
    · intro l hl
      rcases List.mem_cons.mp hl with e | e
      · exact e.symm ▸ r.2
      · exact u.symbols l e

theorem candidate_valid {k m h K : Nat} {bs : List (List Row)}
    (hb : bs ∈ candidates k m h K) : Valid (widthOf k) (h+1) (2*K) bs := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact unpack_valid _ _ _ _

end IntervalSums.Machine.Words.Access
