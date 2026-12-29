/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePhysical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Dependent tables over a bit or pair of bits -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open ReaderData Signed.Gram

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

section
variable {C : Bool → Type}

def flagEquiv (C : Bool → Type) : (C false × C true) ≃ (∀ b, C b) where
  toFun p := fun b => Bool.rec (motive := C) p.1 p.2 b
  invFun v := (v false,v true)
  left_inv _ := rfl
  right_inv v := by funext b; cases b <;> rfl

def rename {A B : Type} (e : A ≃ B) (l : Input A) : Input B where
  data := l.data.map e
  nodup := l.nodup.map e.injective
  complete v := List.mem_map.mpr ⟨e.symm v,l.complete _,e.apply_symm_apply _⟩

def allFlags (g : ∀ b, Input (C b)) : Input (∀ b, C b) :=
  rename (flagEquiv C) (prodOrder (g false) (g true))

def flagsKey (e : ∀ b, C b → Tape) (v : ∀ b, C b) :=
  Frame.encode (e false (v false)) (e true (v true))

theorem flagsKey_inj {e : ∀ b, C b → Tape} (h : ∀ b, Function.Injective (e b)) :
    Function.Injective (flagsKey e) := by
  intro u v he
  obtain ⟨hf,ht⟩ := ReaderData.frame_inj he
  funext b
  cases b
  · exact h false hf
  · exact h true ht

end

section
variable {C : ι → Bool → Type} {e : (i : ι) → ∀ b, C i b → Tape}
    {g : (i : ι) → ∀ b, Input (C i b)} {v : (i : ι) → ∀ b, C i b}

theorem flags_pt (h : ∀ b, PT R x (fun i => table (e i b) (g i b).data)) :
    PT R x (fun i => table (flagsKey (e i)) (allFlags (g i)).data) :=
  ((h false).depProduct (h true)).eq (by
    intro i
    simp only [table,allFlags,rename,List.map_map]
    rfl)

theorem flags_get (b : Bool) (h : PT R x (fun i => flagsKey (e i) (v i))) :
    PT R x (fun i => e i b (v i b)) := by
  unfold flagsKey at h
  cases b
  · exact h.left
  · exact h.right

theorem flags_card [∀ i b, Fintype (C i b)]
    (hb : ∀ b, Bound R (fun i => Fintype.card (C i b))) :
    Bound R (fun i => Fintype.card (∀ b, C i b)) :=
  ((hb false).mul (hb true)).mono (by
    intro i
    rw [← Fintype.card_congr (flagEquiv (C i)),Fintype.card_prod])

end

section
variable {C : Bool × Bool → Type}

def pairsEquiv (C : Bool × Bool → Type) :
    (∀ a b, C (a,b)) ≃ (∀ p, C p) where
  toFun v p := v p.1 p.2
  invFun v a b := v (a,b)
  left_inv _ := rfl
  right_inv _ := rfl

def allPairs (g : ∀ p, Input (C p)) : Input (∀ p, C p) :=
  rename (pairsEquiv C) (allFlags (fun a => allFlags (fun b => g (a,b))))

def pairsKey (e : ∀ p, C p → Tape) (v : ∀ p, C p) :=
  flagsKey (C := fun a => ∀ b, C (a,b))
    (fun a => flagsKey (fun b => e (a,b))) (fun a b => v (a,b))

theorem pairsKey_inj {e : ∀ p, C p → Tape} (h : ∀ p, Function.Injective (e p)) :
    Function.Injective (pairsKey e) :=
  (flagsKey_inj (C := fun a => ∀ b, C (a,b))
    (fun a => flagsKey_inj (fun b => h (a,b)))).comp (pairsEquiv C).symm.injective

end

section
variable {C : ι → Bool × Bool → Type} {e : (i : ι) → ∀ p, C i p → Tape}
    {g : (i : ι) → ∀ p, Input (C i p)} {v : (i : ι) → ∀ p, C i p}

theorem pairs_pt (h : ∀ p, PT R x (fun i => table (e i p) (g i p).data)) :
    PT R x (fun i => table (pairsKey (e i)) (allPairs (g i)).data) := by
  have t := flags_pt (C := fun i a => ∀ b, C i (a,b))
    (g := fun i a => allFlags (fun b => g i (a,b)))
    (e := fun i a => flagsKey (fun b => e i (a,b)))
    (fun a => flags_pt (fun b => h (a,b)))
  exact t.eq (by
    intro i
    simp only [table,allPairs,rename,List.map_map]
    rfl)

theorem pairs_get (p : Bool × Bool) (h : PT R x (fun i => pairsKey (e i) (v i))) :
    PT R x (fun i => e i p (v i p)) := by
  unfold pairsKey at h
  exact flags_get p.2 (flags_get p.1 h)

theorem pairs_card [∀ i p, Fintype (C i p)]
    (hb : ∀ p, Bound R (fun i => Fintype.card (C i p))) :
    Bound R (fun i => Fintype.card (∀ p, C i p)) := by
  have t := flags_card (C := fun i a => ∀ b, C i (a,b))
    (fun a => flags_card (C := fun i b => C i (a,b)) (fun b => hb (a,b)))
  exact t.mono (fun i => (Fintype.card_congr (pairsEquiv (C i))).symm.le)

end

section
variable {T : ι → Type} {e : (i : ι) → T i → Tape}

theorem Ready.flagCase {b : ι → Bool} {A : (i : ι) → Bool → Test (T i)}
    (hb : PT R x (fun i => [b i])) (h : ∀ a, Ready R x e (fun i => A i a)) :
    Ready R x e (fun i => A i (b i)) := by
  apply Ready.select hb
  · have eq (z : {i // b i = false}) : b z = false := z.property
    simp only [eq]
    exact (h false).pull Subtype.val
  · have eq (z : {i // b i = true}) : b z = true := z.property
    simp only [eq]
    exact (h true).pull Subtype.val

theorem Ready.pairs {B : (i : ι) → Bool × Bool → Test (T i)}
    (h : ∀ p, Ready R x e (fun i => B i p))
    (hb : ∀ p, Bound R (fun i => Fintype.card (B i p).State)) :
    Ready R x e (fun i => Test.allOf (B i)) := by
  have hc := pairs_card (C := fun i p => (B i p).State) hb
  have hp : PT R x (fun _ => table seekName (prodOrder flags flags).data) :=
    PT.const (h (false,false)).short _
  apply Ready.allOf (js := fun _ => prodOrder flags flags) hp (fun _ => seekName_inj) hc
  intro κ ix y j hy hj
  unfold seekName pairKey flag at hj
  apply Ready.flagCase (A := fun i a => B (ix i) (a,(j i).2)) hj.left
  intro a
  apply Ready.flagCase (A := fun i b => B (ix i) (a,b)) hj.right
  intro b
  exact ((h (a,b)).pull ix).comp hy

end
end IntervalSums.Machine.Single
