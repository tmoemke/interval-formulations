/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsGenerate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 7 for rational input

The header contains the number of positions, maximum level, maximum cap
and price tolerance. The body contains one record per query, with its
price, level, cap and endpoints. All integer input fields are binary.
The output contains the list of counter vectors at each of the n+1 cuts,
including inactive queries. Each record has one pair of loop counts per
query in input order. The order and multiplicity of the candidates agree
with the list theorem.
-/
namespace IntervalSums.Machine.Words.Lists
open Mass CutDyadic

variable {ι : Type} {R n h K j : ι → ℕ} {x : ι → Tape}

theorem range_pt (hn : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => table ticks (List.range (n i))) := by
  let s := fun (_ : ι) k => Frame.encode (ticks k) (table ticks (List.range k))
  let idx := fun v : (i : ι) × Fin (n i) => v.1
  have hc : Short (fun v => R (idx v)) (fun v => ticks v.2.val) := by
    apply (hn.count_bound.pull idx).mono
    intro v
    rw [length_ticks]
    exact Nat.le_of_lt v.2.isLt
  have hl : Short (fun v => R (idx v)) (fun v => table ticks (List.range v.2.val)) := by
    apply (hc.mul ((hc.scale 2).inc 1)).mono
    intro v
    simp only [table,length_ticks]
    have h := rows_bound ((List.range v.2.val).map ticks) v.2.val (by
      intro y hy
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
      rw [length_ticks]
      exact Nat.le_of_lt (List.mem_range.mp hk))
    rwa [List.length_map,List.length_range] at h
  have z := PT.id (hc.pair hl)
  have f := z.left.pair (PT.const z.input [])
  have next := (Dimensions.tick_add z.left (b := fun _ => 1) (PT.const z.input _)).pair
    (z.right.append f)
  have out := hn.iter s (PT.const hn.input [false]) (next.eq (by
    intro v
    simp only [s,List.range_succ,table_append]
    rfl))
  exact out.right

def query {A : Type} (ω : A → ℚ) (lev : A → ℕ) (cap : ℕ → ℕ) (a b : A → ℕ) (v : A) :=
  Frame.encode (ratField (ω v)) (Frame.encode (field (lev v))
    (Frame.encode (field (a v)) (Frame.encode (field (b v)) (field (cap (lev v))))))

def width (m h K : ℕ) (ρ : ℚ) := 2*K * CutCode.rankBits (precision K 1 ρ) m h

def lists {A : Type} [Fintype A] (n h K : ℕ) (ρ : ℚ) (ω : A → ℚ) (lev : A → ℕ)
    (cap : ℕ → ℕ) (a b : A → ℕ) :=
  CutTables.tables n h K (precision K 1 ρ) (copies ω) lev cap a b

variable {I : ι → Type} [∀ i, Fintype (I i)] {l : (i : ι) → List (I i)}
  {a b lev : (i : ι) → I i → ℕ} {cap : ι → ℕ → ℕ}
  {ω : (i : ι) → I i → ℚ} {ρ : ι → ℚ}

theorem prepare (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (ω i) (lev i) (cap i) (a i) (b i)) (l i)))
    (hh : Bound R h) (hK : Bound R K)
    (ht : ∀ i v, lev i v ≤ h i) (hc : ∀ i v, cap i (lev i v) ≤ K i) :
    PT R x (fun i => table (Tables.query (copies (ω i)) (lev i) (cap i)
      (a i) (b i)) (l i)) := by
  let idx := fun v : StepIndex l => v.1
  have z := ha.localInput.left
  unfold query at z
  have u := ha.localInput.right
  have hs := (ha.sumMapRat ω z.left).eq (z := fun i => ratField (∑ v, ω i v))
    (fun i => by rw [Generate.order_sum (hl i)])
  have hm := ha.size.countNat.eq (z := fun i => field (Fintype.card (I i)))
    (fun i => by rw [(hl i).length])
  have hw := PT.cutCopies (I := fun v => I (idx v)) (ω := fun v => ω (idx v)) (q := record l)
    (u.comp (hm.pull idx)) z.left (u.comp (hs.pull idx))
  have level := z.right.left.ticksNat ((hh.pull idx).mono (fun v => ht _ _))
  have limit := z.right.right.right.right.ticksNat ((hK.pull idx).mono (fun v => hc _ _))
  exact ha.tabulate _ (hw.pair (level.pair
    (z.right.right.left.pair (z.right.right.right.left.pair limit))))

theorem pt (hl : ∀ i, Order (l i))
    (ha : PT R x (fun i => table (query (ω i) (lev i) (cap i) (a i) (b i)) (l i)))
    (hn : PT R x (fun i => field (n i))) (hh : PT R x (fun i => field (h i)))
    (hK : PT R x (fun i => field (K i))) (hp : PT R x (fun i => ratField (ρ i)))
    (bn : Bound R n) (bh : Bound R h) (bK : Bound R K)
    (hb : Bound R (fun i => 2^(width (Fintype.card (I i)) (h i) (K i) (ρ i))))
    (ht : ∀ i v, lev i v ≤ h i) (hc : ∀ i v, cap i (lev i v) ≤ K i) :
    PT R x (fun i => table (fun j => Tables.listBits (l i) (lists (n i) (h i) (K i)
      (ρ i) (ω i) (lev i) (cap i) (a i) (b i) j)) (List.range (n i+1))) := by
  have one : PT R x (fun _ => field 1) := PT.const hn.input _
  have hx := prepare hl ha bh bK ht hc
  have k := hK.cutPrecision one hp
  have cuts := range_pt ((hn.addNat one).ticksNat (bn.inc 1))
  let idx := fun v : StepIndex (fun i => List.range (n i+1)) => v.1
  have z := cuts.localInput
  have p := z.right
  exact cuts.tabulate _ (Tables.pt (fun v => hl (idx v)) (p.comp (hx.pull idx))
    (p.comp (hn.pull idx)) (p.comp ((hh.ticksNat bh).pull idx))
    (p.comp ((hK.ticksNat bK).pull idx)) (p.comp (k.pull idx)) z.left.countNat
    (hb.pull idx) (fun v => hc _) (fun v => ht _))


structure Input where
  m : ℕ
  n : ℕ
  h : ℕ
  K : ℕ
  ρ : ℚ
  ω : Fin m → ℚ
  lev : Fin m → ℕ
  cap : ℕ → ℕ
  a : Fin m → ℕ
  b : Fin m → ℕ
  price : ∀ i, 0 ≤ ω i
  tolerance : 0 < ρ
  level_le : ∀ i, lev i ≤ h
  cap_pos : ∀ t ≤ h, 0 < cap t
  cap_le : ∀ t ≤ h, cap t ≤ K
  endpoints : ∀ i, a i ≤ b i
  length : ∀ i, b i ≤ n

namespace Input

def tape (i : Input) := Frame.encode (field i.n) (Frame.encode (field i.h)
  (Frame.encode (field i.K) (Frame.encode (ratField i.ρ)
    (table (query i.ω i.lev i.cap i.a i.b) (List.finRange i.m)))))

def B (i : Input) := width i.m i.h i.K i.ρ

def budget (i : Input) := i.tape.length + i.n + i.h + i.K + 2^i.B

def values (i : Input) := lists i.n i.h i.K i.ρ i.ω i.lev i.cap i.a i.b

def print (i : Input) (v : ℕ → List (CutLists.Pair (Fin i.m))) :=
  table (fun j => Tables.listBits (List.finRange i.m) (v j)) (List.range (i.n+1))

def result (i : Input) := i.print i.values

theorem order (i : Input) : Order (List.finRange i.m) :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

theorem pt : PT budget tape result := by
  have b := Bound.base budget
  have h : Short budget tape := b.mono (by intro i; unfold budget; generalize 2^i.B = k; omega)
  unfold tape at h
  have z := PT.id h
  apply Lists.pt (I := fun i : Input => Fin i.m) order z.right.right.right.right
    z.left z.right.left z.right.right.left z.right.right.right.left
  · exact b.mono (by intro i; unfold budget; generalize 2^i.B = k; omega)
  · exact b.mono (by intro i; unfold budget; generalize 2^i.B = k; omega)
  · exact b.mono (by intro i; unfold budget; generalize 2^i.B = k; omega)
  · apply b.mono
    intro i
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _
  · exact fun i => i.level_le
  · exact fun i v => i.cap_le _ (i.level_le v)

theorem guarantee (i : Input) :
    CutLists.ListGuarantee i.n i.h i.B (fun v => (i.ω v : ℝ)) i.ρ i.lev i.cap i.a i.b
      i.values := by
  rcases isEmpty_or_nonempty (Fin i.m) with he | he
  · have size (j : ℕ) : (i.values j).length = 2^i.B := by
      rw [values,lists,CutTables.length_tables,Fintype.card_fin]
      rfl
    refine ⟨size,fun _ _ _ a => isEmptyElim a,?_⟩
    intro E _
    have h (j : ℕ) : ∃ a, a ∈ i.values j :=
      List.length_pos_iff_exists_mem.mp (by rw [size]; positivity)
    choose z hz using h
    exact ⟨z,hz,by simp⟩
  have hK : 0 < i.K := (i.cap_pos 0 (Nat.zero_le _)).trans_le (i.cap_le _ (Nat.zero_le _))
  have hr : 0 < (i.ρ : ℝ) := by exact_mod_cast i.tolerance
  obtain ⟨hk,hp⟩ := CutLists.precision hr hK
  have pk : precision i.K 1 i.ρ = ⌈24 * (i.K : ℝ) / (i.ρ : ℝ)⌉₊ := by
    rw [precision_eq,Nat.cast_one,div_one]
  unfold values lists B width
  rw [pk,copies_eq]
  have h := CutTables.tables_spec (fun v => (i.ω v : ℝ)) (fun v => by exact_mod_cast i.price v)
    hk hp i.lev i.cap i.a i.b i.level_le i.cap_pos i.cap_le i.endpoints i.length

  rwa [Fintype.card_fin] at h

theorem frame_inj {a b x y : Tape} (h : Frame.encode a x = Frame.encode b y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | nil => cases b <;> simp [Frame.encode] at h ⊢; exact h
  | cons c a ih =>
    cases b with
    | nil => simp [Frame.encode] at h
    | cons d b =>
      simp only [Frame.encode,List.cons.injEq,true_and] at h
      obtain ⟨rfl,rfl⟩ := ih h.2
      rw [h.1]
      exact ⟨rfl,rfl⟩

theorem rows_injective : Function.Injective rows := by
  intro l
  induction l with
  | nil =>
    intro r hr
    cases r with
    | nil => rfl
    | cons a r => cases a <;> contradiction
  | cons a l ih =>
    intro r hr
    cases r with
    | nil => cases a <;> contradiction
    | cons b r =>
      rw [rows_cons,rows_cons] at hr
      obtain ⟨rfl,h⟩ := frame_inj hr
      rw [ih h]

theorem vector_injective (i : Input) : Function.Injective (Tables.vector (List.finRange i.m)) := by
  intro p q he
  have h := List.map_inj_left.mp (rows_injective he)
  have g (v : Fin i.m) := frame_inj (h v (List.mem_finRange v))
  have tick {s t : ℕ} (ht : ticks s = ticks t) : s = t := by
    simpa only [length_ticks] using congrArg List.length ht
  exact Prod.ext (funext fun v => tick (g v).1) (funext fun v => tick (g v).2)

theorem print_injective (i : Input) {v w : ℕ → List (CutLists.Pair (Fin i.m))}
    (he : i.print v = i.print w) {j : ℕ} (hj : j ≤ i.n) : v j = w j := by
  have h := List.map_inj_left.mp (rows_injective he) j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact List.map_injective_iff.mpr i.vector_injective (rows_injective h)

open Multitape SumProgram

/-- One uniform machine. The same decoded lists that satisfy the
universal guarantee are the lists present on the final tape. -/
theorem tapes :
    ∃ (p : Prog) (d : ℕ), ∀ i : Input,
      let tm := compile p.machine
      let src := setup (p.start, streams i.tape [])
      CutLists.ListGuarantee i.n i.h i.B (fun v => (i.ω v : ℝ)) i.ρ i.lev i.cap i.a i.b i.values ∧
      ∃ j ≤ (i.budget+2)^d, ∃ q, tm.Halts j src (setup (q,streams i.result [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          space b.2 ≤ i.tape.length + 4*(i.budget+2)^d + 4 := by
  obtain ⟨p,d,h⟩ := pt.tapes
  exact ⟨p,d,fun i => ⟨i.guarantee,h i⟩⟩

end Input
end IntervalSums.Machine.Words.Lists
