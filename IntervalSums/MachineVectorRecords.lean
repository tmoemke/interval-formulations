/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorGroups

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Listing all last-event records

Each alphabet consists of all padded slot indices. One power gives
the possible histories at a single level. A second power combines
the levels. Finally take two independent copies for the two directions.
-/
namespace IntervalSums.Machine.VectorLP.Records
open CutGraph.Enumeration CutUniform Path.Counter

def fields {C A : Type} (e : A → Tape) (cs : List C) (f : C → A) :=
  table (fun c => e (f c)) cs

theorem assignment_names {C A : Type} [DecidableEq C] (l : List A) (d : A) (e : A → Tape)
    (cs : List C) (h : cs.Nodup) :
    (assignments l d cs).map (fields e cs) = words (l.map e) cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.nodup_cons] at h
    rw [List.length_cons, words,← ih h.2]
    let tail := assignments l d cs
    have eq (a : A) (f : C → A) :
        fields e (c::cs) (fun i => if i = c then a else f i) =
        Frame.encode (e a) (fields e cs f) := by
      unfold fields
      simp only [table_cons,ite_true]
      apply congrArg (Frame.encode (e a))
      unfold table
      apply congrArg rows
      apply List.map_congr_left
      intro i hi
      rw [if_neg (show i ≠ c from fun he => h.1 (he ▸ hi))]
    change (l.flatMap (fun a => tail.map fun f i => if i = c then a else f i)).map _ =
      ((l.map e).flatMap fun u => (tail.map (fields e cs)).map (Prod.mk u)).map _
    simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,eq]
    rfl

theorem mem {A : Type} {v : List A} (enum : ∀ a, a ∈ v) (d : A) (n : ℕ)
    (f : Fin n → A) : f ∈ assignments v d (List.finRange n) := by
  obtain ⟨g,hg,hf⟩ := assignments_complete enum d (List.finRange n) f
  rw [← show g = f from funext fun i => hf i (List.mem_finRange i)]
  exact hg

def base (u : ℕ) := List.finRange (2^(u.log2+1))

def level (u K : ℕ) :=
  assignments (base u) ⟨0,by positivity⟩ (List.finRange K)

def records (u h K : ℕ) :=
  assignments (level u K) (fun _ => ⟨0,by positivity⟩) (List.finRange (h+1))

def pairs (u h K : ℕ) := (records u h K) ×ˢ (records u h K)

theorem complete {u h K : ℕ} (r : Record u h K × Record u h K) : r ∈ pairs u h K := by
  have hc : ∀ v, v ∈ records u h K := mem (mem List.mem_finRange _ _) _ _
  exact List.mem_product.mpr ⟨hc _,hc _⟩

theorem length (u h K : ℕ) : (pairs u h K).length = 2^bits u h K := by
  simp only [pairs,records,level,base,List.length_product,assignments_length,
    List.length_finRange,← pow_mul,← pow_add,bits]
  congr 1
  ring

variable {ι : Type} {R n u h K : ι → ℕ} {x : ι → Tape}

theorem assignments_pt {A : ι → Type} {l : (i : ι) → List (A i)}
    {e : (i : ι) → A i → Tape} (d : (i : ι) → A i)
    (hl : PT R x (fun i => table (e i) (l i)))
    (hn : PT R x (fun i => ticks (n i)))
    (hp : ∀ i, 0 < (l i).length)
    (hb : Bound R (fun i => (l i).length ^ n i)) :
    PT R x (fun i => table (fields (e i) (List.finRange (n i)))
      (assignments (l i) (d i) (List.finRange (n i)))) := by
  unfold table at hl
  have hw := words_pt hl hn (by simpa only [List.length_map] using hp)
    (by simpa only [List.length_map] using hb)
  exact hw.eq (fun i => by rw [table,assignment_names _ _ _ _ (List.nodup_finRange _),
    List.length_finRange])

def slotName {u : ℕ} (a : Fin (2^(u.log2+1))) := field a.val
def rowName {u K : ℕ} := fields (slotName (u := u)) (List.finRange K)
def name {u h K : ℕ} := fields (rowName (u := u) (K := K)) (List.finRange (h+1))

theorem small (u h K : ℕ) (hK : 0 < K) : 2^(u.log2+1) ≤ 2^bits u h K := by
  exact Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem pt (hu : PT R x (fun i => field (u i))) (hh : PT R x (fun i => ticks (h i)))
    (hk : PT R x (fun i => ticks (K i))) (hp : ∀ i, 0 < K i)
    (hb : Bound R (fun i => 2^bits (u i) (h i) (K i))) :
    PT R x (fun i => table (pairKey name name) (pairs (u i) (h i) (K i))) := by
  have ha := hu.tickDigits.powTwo.ticksNat (hb.mono (fun i => small _ _ _ (hp i)))
  have ha' := Words.Lists.range_pt ha
  have a : PT R x (fun i => table (slotName (u := u i)) (base (u i))) :=
    range_fin_pt field (ha'.tabulate _ ha'.localInput.left.countNat)
  have f : PT R x (fun i => ticks (h i+1)) :=
    (hh.append (PT.const hh.input (ticks 1))).eq (fun _ => ticks_append _ _)
  have hb' : Bound R (fun i => (records (u i) (h i) (K i)).length) := hb.mono (by
    intro i
    rw [← length,pairs,List.length_product]
    exact Nat.le_mul_of_pos_right _ (by simp [records,level,base,assignments_length]; positivity))
  simp only [records,assignments_length,List.length_finRange] at hb'
  have hb'' := hb'.mono (g := fun i => (level (u i) (K i)).length)
    (fun _ => Nat.le_self_pow (Nat.succ_ne_zero _) _)
  simp only [level,assignments_length,List.length_finRange] at hb''
  have b := assignments_pt (fun _ => ⟨0,by positivity⟩) a hk
    (by intro i; simp only [base,List.length_finRange]; positivity) hb''
  have c := assignments_pt (fun _ _ => ⟨0,by positivity⟩) b f
    (by intro i; simp only [base,assignments_length,List.length_finRange]; positivity) hb'
  exact product_pt c c

end IntervalSums.Machine.VectorLP.Records
