/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderCostTable
public import IntervalSums.GramReaderCostInput
public import IntervalSums.GramWork
public import IntervalSums.RationalBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executing the Gram program with materialized readers

`prepare` traverses the actual index type of the matrix. Every coefficient
lookup in a tensor performs two table scans. We reserve space for both scans
at *every* step of the original Gram program, even at writes and additions.
The charge for proposing the reader indices is passed separately.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Flow Flow.TreeGram Finset Enumerate Grammar Upper Upper.NamedKey.GridFit

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {B c u v e w : ℕ}

section Family
variable {T J : Type} [Fintype T] [Fintype J] (D : J → Test T) (visits : J → ℕ)

def prepare := ∑ i, (store (D i).read (visits i)).ops

theorem prepare_le (hB : 2 ≤ B) (ht : Within B (Fintype.card T) 104)
    (hi : Within B (Fintype.card J) 18)
    (hs : ∀ i, Within B (D i).states (u+1)) (hv : ∀ i, Within B (visits i) e) :
    Within B (prepare D visits) (18 + (330 + 7*u + 2*e)) := by
  have ha (i : J) : (store (D i).read (visits i)).ops ≤ B^(330 + 7*u + 2*e) :=
    store_within _ _ hB ht (hs i) (hv i)
  have h := sum_le_card_nsmul univ _ _ (fun i _ => ha i)
  rw [card_univ,smul_eq_mul] at h
  exact h.trans (hi.mul (show Within B (B^(330 + 7*u + 2*e)) (330 + 7*u + 2*e) from le_rfl))

variable [DecidableEq T]

theorem scan_le (i : J) (a : Address T (D i).State) :
    ((store (D i).read (visits i)).read a).ops ≤ 2 * prepare D visits :=
  (read_ops ..).trans (Nat.mul_le_mul_left _ (single_le_sum
    (f := fun j => (store (D j).read (visits j)).ops) (fun _ _ => Nat.zero_le _) (mem_univ i)))

theorem tensor_scan_le (i j : J) (a : Address T (D i).State) (b : Address T (D j).State) :
    (TreeGram.Work.times ((store (D i).read (visits i)).read a)
      ((store (D j).read (visits j)).read b)).ops ≤ 1 + 4 * prepare D visits := by
  have := scan_le D visits i a
  have := scan_le D visits j b
  simp only [TreeGram.Work.times]
  omega

end Family

/-- Reserve a full scale lookup for every primitive of the endpoint
coordinate computation, including both endpoints of all input queries.
The factor 1024 covers the fixed arithmetic and case tests per visit. -/
def operations (i proposals tables gram : ℕ) :=
  Counted.startup i + (proposals + tables + gram * (1+4*tables)) *
    perVisit i

def stepsPower (u e : ℕ) := 2700 + 30*u + 4*e

def power (u v e r : ℕ) :=
  stepsPower u e + (stepsPower u e + u + 4*v + 5000)*r

private theorem total_le {i L operands proposals tables gram r : ℕ} (hB : 1024 ≤ B)
    (hi : i ≤ B) (hL : L ≤ B) (ho : Within B operands (2*v+4000))
    (hp : Within B proposals 900) (ht : Within B tables (18 + (330 + 7*u + 2*e)))
    (hg : Within B gram (1000+16*u)) :
    Within B (Enumerate.Data.charge (operations i proposals tables gram)
      (L + operands + stepBits (B^(u+2*v+148))) r) (power u v e r) := by
  have hb : 2 ≤ B := by omega
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₃ := Within.one (show 3 ≤ B by omega)
  have h₄ := Within.one (show 4 ≤ B by omega)
  have h := Within.add hb (hp.add hb ht)
    (hg.mul (h₁.add hb (h₄.mul ht)))
  obtain ⟨hstart,haccess⟩ := Counted.overhead hB hi
  have hc := ((Within.one hB).mul ((h₃.mul (Within.one hi)).add hb h₁)).mul haccess
  have hs : Within B (operations i proposals tables gram) (stepsPower u e) :=
    Within.raise hb (hstart.add hb (h.mul hc)) (by unfold stepsPower; omega)
  have ha : Within B (Enumerate.Data.pointer (operations i proposals tables gram))
      (stepsPower u e + 2) :=
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (hs.add hb h₁)
  have hw : Within B (B^(u+2*v+148)) (u+2*v+148) := le_rfl
  have hq := Within.add hb ((Within.one hb).mul (hw.add hb h₁)) h₁
  have hz : Within B (L + operands + stepBits (B^(u+2*v+148)) +
      Enumerate.Data.pointer (operations i proposals tables gram))
      (stepsPower u e + u + 4*v + 5000) :=
    Within.raise hb ((((Within.one hL).add hb ho).add hb hq).add hb ha) (by omega)
  exact hs.mul (hz.pow r)

section Program

def cached {n H D k K : ℕ} {S A I Z C : Type} [DecidableEq A]
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (M : C → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (Y : Z → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (visits : Index C A Z n H K → ℕ) [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (Decorated.Tuple P X δ H D (TurnRead.rules k))]
    [DecidableEq (Decorated.Tuple P X δ H D (TurnRead.rules k))]
    [Fintype (Nodes n H D k S)] [DecidableEq (Nodes n H D k S)]
    [DecidablePred (Decorated.grammar P X δ H D (TurnRead.rules k)).root] :=
  outputTable (Q := fun i => (Grammar.tests (K := K) id M Y i).State)
    (Decorated.grammar P X δ H D (TurnRead.rules k))
    (fun i => fetch (Grammar.tests (K := K) id M Y i).read (visits i))


variable {n m : ℕ} {S A I Z C : Type} [Fintype I] [Fintype A] [Fintype Z] [Fintype C]
    [DecidableEq A] [DecidableEq Z] [DecidableEq C]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}

local notation "k₀" => Size.memory m
local notation "T₀" => TurnRead.Choice P V k₀
local notation "N₀" => Nodes n V.H (Scale.digits ε) k₀ S

variable [Fintype (TurnRead.Choice P V (Size.memory m))]
    [DecidableEq (TurnRead.Choice P V (Size.memory m))]
    [Fintype (Nodes n V.H (Scale.digits ε) (Size.memory m) S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) (Size.memory m) S)]
    [DecidablePred (TurnRead.base P V (Size.memory m)).root]
    (X : C → Test (TurnRead.Choice P V (Size.memory m)))
    (Y : Z → Test (TurnRead.Choice P V (Size.memory m)))
    (visits : Index C A Z n V.H (Full.cap m) → ℕ)

local notation "D₀" => Grammar.tests (K := Full.cap m) id X Y

theorem cached_eq : cached X Y visits = program X Y (Full.cap m) := by
  unfold cached
  simp only [fetch_eq]
  rfl

/-- The arithmetic width is shared by the reader tables and the matrix.
The equality is of the complete table, including its original counters. -/
def Run (proposals operands L r : ℕ) (R : ℝ) : Prop :=
  cached X Y visits = program X Y (Full.cap m) ∧
  (∀ i j x y, (TreeGram.Work.times ((store (D₀ i).read (visits i)).read x)
    ((store (D₀ j).read (visits j)).read y)).ops ≤ 1 + 4 * prepare D₀ visits) ∧
  ∃ w, Precision X Y (m := m) w ∧
    (∀ i a, Fits w (((store (D₀ i).read (visits i)).read a).val)) ∧
    (Enumerate.Data.charge (operations (Fintype.card I) proposals (prepare D₀ visits)
      (cached X Y visits).ops) (L + operands + stepBits w) r : ℝ) ≤ R

variable [Fintype S]

private theorem same_card {T : Type} {a b : Fintype T} {k : ℕ}
    (ha : Within B (@Fintype.card T a) k) : Within B (@Fintype.card T b) k := by
  rw [Subsingleton.elim b a]
  exact ha

local notation "b₀" => 2^exponent B n (Fintype.card Z) m u c

theorem run {R : ℝ} {proposals operands L r : ℕ} (a : Resources B P V m)
    (hL : L ≤ B) (ho : Within B operands (2*v+4000))
    (hp : Within B proposals 900) (hC : Fintype.card C ≤ B)
    (hc : Within B c v) (hv : ∀ i, Within B (visits i) e)
    (hd : ∃ d, Limits m c d b₀ ∧ (∀ i, Ready B u d b₀ (X i)) ∧ ∀ z, Ready B u d b₀ (Y z))
    (hr : ∀ x, Within B x (power u v e r) → (x:ℝ) ≤ R) :
    Run X Y visits proposals operands L r R := by
  have hb := a.toAllowance.two
  have hN : Within B (Fintype.card N₀) 104 := same_card a.nodes
  have hT : Within B (Fintype.card T₀) 104 := same_card a.choice
  have hi := (matrix_within a.toAllowance.enough a.length a.height a.alphabet a.addresses
    hC a.toAllowance.cap).1
  obtain ⟨d,h,hm,hy⟩ := hd
  have hs : ∀ i, Within B (D₀ i).states (u+1) := states id X Y
    (Within.raise hb (Within.one hb) (Nat.le_add_left _ _))
    (fun i => Within.raise hb (hm i).states (Nat.le_succ u))
    (fun z => Within.raise hb (hy z).states (Nat.le_succ u))
  have hw := a.toAllowance.exponent_le (u := u) a.addresses hc
  refine ⟨cached_eq X Y visits,tensor_scan_le D₀ visits,_,
    precision X Y a.toAllowance a.addresses hc hN hT h hm hy,?_,?_⟩
  · intro i j
    exact store_fits _ _ (weights id X Y h.pos h.le h.shifts (fun i => (hm i).weights)
      (fun z => (hy z).weights) i) h.pos h.le (Within.raise hb hw (by omega)) j
  · rw [cached_eq]
    apply hr
    exact total_le a.large a.inputs hL ho hp (prepare_le D₀ visits hb hT hi hs hv)
      (program_within X Y a.toAllowance.enough a.length a.height a.alphabet a.addresses
        hC a.toAllowance.cap hN hT (fun i => (hm i).states) (fun z => (hy z).states))

end Program
end IntervalSums.Signed.Gram.ReaderCost
