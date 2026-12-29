/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPNumber
public import IntervalSums.MachineCatalogBase
public import IntervalSums.GramTurnInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Names of vertices and tuples in the turn grammar

The name of a production contains the ordinary transition and the three
optional suffixes in transition order. Erasing the proofs preserves
injectivity, so the same names serve for filtering and numbering.
-/
namespace IntervalSums.Machine.LPPT
open Catalog Enumerate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
section

variable {n H D k : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {e : S → Tape} {f : A → Tape}

def source (e : S → Tape) (v : Decorated.State n H D S (Fin (2^k))) :=
  pairKey (state e) (opt fin) v
def candidate (e : S → Tape) (f : A → Tape) (v : Turn.Candidate n H D k S A) :=
  pairKey (Catalog.base e f) (pairKey (opt fin) (pairKey (opt fin) (opt fin))) v
def tuple (e : S → Tape) (f : A → Tape)
    (v : Decorated.Tuple P X δ H D (TurnRead.rules k)) :=
  candidate e f (Turn.eraseTuple v)

theorem action_inj (hf : Function.Injective f) :
    Function.Injective (action (n := n) f) := by
  intro u v h
  cases u <;> cases v <;> simp [action] at h ⊢
  obtain ⟨hl,hr⟩ := ReaderData.frame_inj h
  exact ⟨fin_inj hl, hf hr⟩

theorem branch_inj (he : Function.Injective e) : Function.Injective (branch e) :=
  fun _ _ h => Ordinary.branchCode_inj (opt_inj (pair_inj he (opt_inj he)) h)

theorem source_inj (he : Function.Injective e) :
    Function.Injective (source (n:=n) (H:=H) (D:=D) (k:=k) e) :=
  pair_inj (state_inj he) (opt_inj fin_inj)

theorem candidate_inj (he : Function.Injective e) (hf : Function.Injective f) :
    Function.Injective (candidate (n:=n) (H:=H) (D:=D) (k:=k) e f) :=
  pair_inj (pair_inj (state_inj he) (pair_inj (action_inj hf) (branch_inj (state_inj he))))
    (pair_inj (opt_inj fin_inj) (pair_inj (opt_inj fin_inj) (opt_inj fin_inj)))

theorem tuple_inj (he : Function.Injective e) (hf : Function.Injective f) :
    Function.Injective (tuple (P:=P) (X:=X) (δ:=δ) (H:=H) (D:=D) (k:=k) e f) := by
  intro u v h
  have eq : Turn.eraseTuple u = Turn.eraseTuple v := candidate_inj he hf h
  have hr := congrArg Prod.snd eq
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst eq)) hr)

def order {B : Type} (l : Enumeration B) : Input B := ⟨l.entries,l.nodup,l.listed⟩

end
variable {ι : Type} {R n H D k : ι → ℕ} {x : ι → Tape}
    {S A : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → Input (S i)} {a : (i : ι) → Input (A i)}

theorem tables (hd : ∀ i, 0 < D i)
    (hn : PT R x (fun u => ticks (n u))) (hh : PT R x (fun u => ticks (H u)))
    (h : PT R x (fun u => ticks (D u))) (hk : PT R x (fun u => ticks (k u)))
    (hb : Bound R (fun u => 2^D u)) (hc : Bound R (fun u => 2^k u))
    (hs : PT R x (fun u => table (e u) (s u).data))
    (ha : PT R x (fun u => table (f u) (a u).data)) :
    PT R x (fun u => table (source (e u)) (Turn.sources (n u) (H u) (k u) (hd u) (s u)).entries) ∧
    PT R x (fun u => table (candidate (e u) (f u))
      (Turn.candidates (n u) (H u) (k u) (hd u) (s u) (a u)).entries) := by
  have v := states_pt hd hn hh h hb hs
  have t := (hk.powTwo.ticksNat hc).finRows.optionRows
  have r := actions_pt hn ha
  have b := branches_pt v
  exact ⟨v.depProduct t,(v.depProduct (r.depProduct b)).depProduct
    (t.depProduct (t.depProduct t))⟩

end IntervalSums.Machine.LPPT
