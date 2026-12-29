/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSigma
public import IntervalSums.MachineSingleKeys
public import IntervalSums.MachineListing
public import IntervalSums.GramRawCount

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating dyadic paths and the two sets of marked indices -/
namespace IntervalSums.Machine.Single.Guess
open Enumerate (Input)
open ReaderData Catalog Listing Anchor.Subdivision.Slice
open Words.Dimensions

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n f : ι → ℕ} {x : ι → Tape}

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Way (f : ℕ) := (l : Fin (f+2)) × Bits l.val
abbrev Picks (n f : ℕ) := Way f × Bits n × Bits n
abbrev OptionAt (n f : ℕ) := ↥(options n f)

section
variable {n f : ℕ}

def wayOrder (f : ℕ) : Input (Way f) :=
  sigmaOrder (finOrder (f+2)) fun l => (bits.power l.val).input

def picks (n f : ℕ) : Input (Picks n f) :=
  prodOrder (wayOrder f) (prodOrder (bits.power n).input (bits.power n).input)

def digits (n : ℕ) : Bits n → Tape := (bits.power n).code
def route (f : ℕ) : Way f → Tape := sigmaKey fin fun l => digits l.val
def seq (n f : ℕ) := pairKey (route f) (pairKey (digits n) (digits n))

def mask (s : Finset ℕ) : Bits n := fun i => decide (i.val ∈ s)
def marked (a : Bits n) : Finset ℕ :=
  (Finset.univ.filter fun i => a i).image Fin.val

theorem mem_marked (a : Bits n) (i : Fin n) : i.val ∈ marked a ↔ a i := by
  simp [marked,Fin.val_injective.eq_iff]

theorem marked_lt (a : Bits n) : marked a ⊆ Finset.range n := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr j.isLt

theorem mask_marked (a : Bits n) : mask (n := n) (marked a) = a := by
  funext i
  simp [mask,mem_marked]

theorem marked_mask {s : Finset ℕ} (h : s ⊆ Finset.range n) :
    marked (mask (n := n) s) = s := by
  ext i
  by_cases hi : i < n
  · exact (mem_marked (mask s) ⟨i,hi⟩).trans decide_eq_true_iff
  exact iff_of_false (fun h' => hi (Finset.mem_range.mp (marked_lt _ h')))
    (fun h' => hi (Finset.mem_range.mp (h h')))

theorem path_lt (w : OptionAt n f) : w.val.1.length < f+2 := by
  obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp w.property).1
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
  rw [← he,List.length_ofFn]
  exact Finset.mem_range.mp hj

def decode (w : Picks n f) : OptionAt n f :=
  ⟨(List.ofFn w.1.2,marked w.2.1,marked w.2.2),Finset.mem_product.mpr
    ⟨mem_paths (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ w.1.1.isLt),
     Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (marked_lt _),
        Finset.mem_powerset.mpr (marked_lt _)⟩⟩⟩

def encode (w : OptionAt n f) : Picks n f :=
  (⟨⟨w.val.1.length,path_lt w⟩,w.val.1.get⟩,mask w.val.2.1,mask w.val.2.2)

theorem decode_encode (w : OptionAt n f) : decode (encode w) = w := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_product.mp w.property).2
  apply Subtype.ext
  exact Prod.ext (List.ofFn_get _) (Prod.ext (marked_mask (Finset.mem_powerset.mp hl))
    (marked_mask (Finset.mem_powerset.mp hr)))

theorem decode_inj : Function.Injective (decode (n := n) (f := f)) := by
  rintro ⟨⟨⟨l,h⟩,a⟩,b,c⟩ ⟨⟨⟨j,g⟩,d⟩,e,u⟩ he
  have he : (List.ofFn a,marked b,marked c) = (List.ofFn d,marked e,marked u) := congrArg Subtype.val he
  obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have ha := congrArg List.length h₁
  simp only [List.length_ofFn] at ha
  subst j
  have hb : b = e := by simpa only [mask_marked] using congrArg (mask (n := n)) h₂
  have hc : c = u := by simpa only [mask_marked] using congrArg (mask (n := n)) h₃
  have hd : a = d := List.ofFn_injective h₁
  subst e u d
  rfl

def choices (n f : ℕ) : Input (OptionAt n f) where
  data := (picks n f).data.map decode
  nodup := (picks n f).nodup.map decode_inj
  complete w := List.mem_map.mpr ⟨encode w,(picks n f).complete _,decode_encode _⟩

def key (n f : ℕ) (w : OptionAt n f) := seq n f (encode w)

theorem key_inj (n f : ℕ) : Function.Injective (key n f) := by
  have ht (l : ℕ) : Function.Injective (digits l) := (bits.power l).inj
  exact (pair_inj (sigma_inj fin_inj (fun _ => ht _)) (pair_inj (ht n) (ht n))).comp
    (Function.LeftInverse.injective decode_encode)

theorem tape (n f : ℕ) : table (key n f) (choices n f).data =
    table (seq n f) (picks n f).data := by
  have he : key n f ∘ decode = seq n f := by
    funext w
    exact congrArg (seq n f) (decode_inj (decode_encode _))
  simp only [table,choices,List.map_map,he]

end

end IntervalSums.Machine.Single.Guess
