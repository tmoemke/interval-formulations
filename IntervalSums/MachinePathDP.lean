/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathSchedule

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Backward recursion, widths and the complete tape bound

A vertex in the table is indexed by the edge immediately preceding
the suffix. The first layer has a single unrestricted predecessor.
The empty suffix has value zero and code zero. If there are m edges,
each prepending operation adds one base-(m+1) digit. The path code
has a linear width bound in the number of layers even for graphs
with exponentially many feasible paths.
-/
namespace IntervalSums.Machine.Path.DP
open Enumerate (Input)
open Layer Schedule

variable {V G : Type} [DecidableEq G] [DecidableEq V]
  (src dst : G → V) (o : Input G)

def follows : Option G → G → Bool
  | none,_ => true
  | some a,e => decide (dst a = src e)

def choices (allow : G → Bool) (a : Option G) :=
  o.data.filter fun e => allow e && follows src dst a e

def result : (n : Nat) → (Fin n → G → Bool) → (Fin n → G → Rat) → Option G → Cell
  | 0,_,_,_ => some (0,0)
  | n+1,allow,w,a =>
    let f := result n (fun j => allow j.succ) (fun j => w j.succ)
    rowBest o (w 0) (fun e => f (some e)) (choices src dst o (allow 0) a)

def initial : (n : Nat) → List (Option G) → Tape
  | 0,pre => entries (pre.map fun _ => some (0,0))
  | _+1,_ => table o (fun _ => some (0,0))

def commands : (n : Nat) → (Fin n → G → Bool) → (Fin n → G → Rat) →
    List (Option G) → Tape → Tape
  | 0,_,_,_ => id
  | n+1,allow,w,pre =>
    let c := commands n (fun j => allow j.succ) (fun j => w j.succ) (o.data.map some)
    Schedule.push c (instructions o (w 0) (pre.map (choices src dst o (allow 0))))

def Small (q : Nat) (a : Cell) :=
  Dot.width (key a) ≤ q ∧ Dot.width (score a) ≤ q

theorem small_fits {q s : Nat} {a : Cell} (h : Small q a) (hs : 4*q+3 ≤ s) : Fits s a := by
  obtain ⟨_,_⟩ := h
  have := Dot.encoded_upper (key a)
  have := Dot.encoded_upper (score a)
  constructor <;> omega

theorem small_none {q : Nat} (h : 1 ≤ q) : Small q none := ⟨h,h⟩

theorem small_best {q : Nat} {ts : List Term} (hq : 1 ≤ q)
    (ht : ∀ t ∈ ts, Small q t.result) : Small q (best ts) := by
  suffices ∀ a, Small q a → Small q (ts.foldl step a) from this none (small_none hq)
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih =>
    intro a ha
    apply ih (fun u hu => ht _ (List.mem_cons_of_mem _ hu))
    have hh := ht _ List.mem_cons_self
    unfold step keep
    split
    · exact ha
    · split <;> assumption

theorem nat_width (k : Nat) : Dot.width (k : Rat) ≤ k+1 := by
  have h := digits_le (n := k) (b := k+1) (by omega)
    ((Nat.lt_succ_self k).trans (Nat.lt_two_pow_self))
  rw [Dot.width,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,
    show digits 1 = 1 from rfl]
  omega

def growth (m d : Nat) := 2*m+d+6
def width (m d n : Nat) := 1+n*growth m d
def limit (m d n : Nat) := 4*width m d n+3

variable {n m d s : Nat}

theorem extend_width (w : G → Rat) (f : G → Cell) (e : G)
    (h : Small (width m d n) (f e)) (hw : Dot.width (w e) ≤ d)
    (hm : o.data.length ≤ m) :
    Small (width m d (n+1)) (atEdge o w f e).result := by
  have hb := nat_width (o.data.length+1)
  have hi := nat_width (o.data.idxOf e)
  have := List.idxOf_lt_length_iff.mpr (o.complete e)
  have eq : width m d (n+1) = width m d n + growth m d := by
    rw [width,width,Nat.succ_mul,Nat.add_assoc]
  rw [eq]
  simp only [Small,atEdge,Term.result] at h ⊢
  cases ef : f e with
  | none =>
    exact small_none (by unfold width;omega)
  | some a =>
    rw [ef] at h
    obtain ⟨h₁,h₂⟩ := h
    simp only [Option.map_some,key,score,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h₁ h₂ ⊢
    have hu := Dot.width_mul (a.1 : Rat) (↑o.data.length+1)
    have hv := Dot.width_add ((a.1 : Rat)*(↑o.data.length+1)) (o.data.idxOf e)
    have hz := Dot.width_add (w e) a.2
    rw [Nat.cast_add,Nat.cast_one] at hb
    unfold growth
    constructor <;> omega

theorem result_width (allow : Fin n → G → Bool) (w : Fin n → G → Rat)
    (hw : ∀ j e, Dot.width (w j e) ≤ d) (hm : o.data.length ≤ m) (a : Option G) :
    Small (width m d n) (result src dst o n allow w a) := by
  induction n generalizing a with
  | zero =>
    rw [result,width,Nat.zero_mul]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [result,rowBest]
    apply small_best (by unfold width;omega)
    intro t ht
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    exact extend_width o _ _ e
      (ih _ _ (fun j => hw j.succ) _ ) (hw _ e) hm

theorem ready (w : G → Rat) (f : G → Cell) (es : List G)
    (hw : ∀ e, Dot.width (w e) ≤ d) (hf : ∀ e, Small (width m d n) (f e))
    (hm : o.data.length ≤ m) (hs : limit m d (n+1) ≤ s) :
    Ready s (es.map (atEdge o w f)) := by
  intro t ht
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
  refine ⟨?_,small_fits (extend_width o w f e (hf e) (hw e) hm) hs⟩
  have hb := nat_width (o.data.length+1)
  have hi := nat_width (o.data.idxOf e)
  have := List.idxOf_lt_length_iff.mpr (o.complete e)
  have := Dot.encoded_upper (o.data.length+1 : Nat)
  have := Dot.encoded_upper (o.data.idxOf e)
  have := Dot.encoded_upper (w e)
  have := hw e
  have he : limit m d (n+1) = 4*(width m d n + growth m d)+3 := by
    rw [limit,width,width,Nat.succ_mul n,Nat.add_assoc]
  rw [he,growth] at hs
  exact ⟨small_fits (hf e) (by omega),by dsimp only [atEdge];omega,
    by dsimp only [atEdge];omega,by dsimp only [atEdge];omega⟩

omit [DecidableEq G] in
theorem initial_succ (n : Nat) (pre : List (Option G)) :
    initial o (n+1) pre = initial o n (o.data.map some) := by
  cases n with
  | zero => rw [initial,initial,List.map_map]; rfl
  | succ n => rfl

theorem trace (allow : Fin n → G → Bool) (w : Fin n → G → Rat)
    (hw : ∀ j e, Dot.width (w j e) ≤ d) (hm : o.data.length ≤ m) (hs : limit m d n ≤ s)
    (pre : List (Option G)) (hp : pre.length ≤ m) :
    Trace s m n (initial o n pre) (commands src dst o n allow w pre)
      (entries (pre.map (result src dst o n allow w))) := by
  have hs₀ : 7 ≤ s := by unfold limit width at hs; omega
  induction n generalizing pre with
  | zero =>
    have he : (initial o 0 pre).length ≤ total s m := by
      rw [initial]
      refine (length_entries (s := s) _ ?_).trans (Nat.mul_le_mul_right _ (by
        rw [List.length_map]; exact hp))
      intro a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨hs₀,hs₀⟩
    rw [show result src dst o 0 allow w = fun _ => some (0,0) from rfl]
    exact init he
  | succ n ih =>
    let w' := fun j : Fin n => w j.succ
    let a' := fun j : Fin n => allow j.succ
    let f := fun e => result src dst o n a' w' (some e)
    let rows := pre.map (choices src dst o (allow 0))
    have h' : ∀ j e, Dot.width (w' j e) ≤ d := fun j => hw j.succ
    have hs' : limit m d n ≤ s := by
      unfold limit width at hs ⊢
      rw [Nat.succ_mul n] at hs
      omega
    have hf (e) : Small (width m d n) (f e) := result_width src dst o a' w' h' hm (some e)
    have hrows : ReadyLayer o (w 0) f s m rows := by
      refine ⟨by rw [List.length_map]; exact hp,?_⟩
      intro es he
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
      exact ⟨(List.length_filter_le _ _).trans hm,ready o _ _ _ (hw 0) hf hm hs⟩
    obtain ⟨hc,hz,hr⟩ := prepare o (w 0) f rows hs₀ hrows (fun e => small_fits (hf e) hs') hm
    have prev := ih a' w' h' hs' (o.data.map some) (by rw [List.length_map]; exact hm)
    rw [List.map_map] at prev
    have htrace : Trace s m n (initial o n (o.data.map some))
        (commands src dst o n a' w' (o.data.map some)) (table o f) := prev
    rw [initial_succ]
    have h := htrace.push hc hz hr
    simp only [rows,List.map_map] at h
    exact h

end IntervalSums.Machine.Path.DP
