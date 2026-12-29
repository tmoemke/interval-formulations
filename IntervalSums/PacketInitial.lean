/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ProbeStart
public import IntervalSums.SignedLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling error at the first list of a live role

A continuation may depend on the entire sampled tree. For monotone
continuations only the number of ordered target labels enters the
estimate, even for repetitions of a cut with different scores.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Lengths
open Classical Flow Real
noncomputable section

def initialCost (q t l : ℕ) (W A : ℝ) (N : ℕ) :=
  2 * W * (A * Real.sqrt (2 * Real.log (2 * N) / slots q t l))

def initialGap {X G T : Type} (q t l : ℕ) (W : ℝ) (w : Law X)
    (F : G → X → ℝ) (z : T → Fin (slots q t l) → X) (choose : T → G) (x : T) :=
  W * ((Law.uniform (Fin (slots q t l))).avg (fun i => F (choose x) (z x i)) -
    w.avg (F (choose x)))

variable {q t l M r N : ℕ} {W : ℝ}

/-- The binomial coefficient bound uses the ratio of the two arguments.
Keeping the factorial here prevents a factor of log q in the charge. -/
private theorem log_histogram (hM : 0 < M) (hN : N ≤ (r + M - 1).choose (M-1))
    {D : ℝ} (hd : 1 ≤ D) (hr : (r:ℝ) + M ≤ D * M) :
    Real.log (2 * (N:ℝ)) ≤ Real.log 2 + M * Real.log D + M := by
  have hd' : 0 < D := lt_of_lt_of_le zero_lt_one hd
  by_cases hn : N = 0
  · rw [hn,Nat.cast_zero,mul_zero,Real.log_zero]
    have hd0 := Real.log_nonneg hd
    have h20 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  have hb : (N:ℝ) ≤ D ^ M * Real.exp M := by
    have h : N ≤ (r+M).choose M := by
      have hh := Nat.choose_succ_succ' (r+M-1) (M-1)
      rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel hM] at hh
      omega
    calc
      _ ≤ ((r+M).choose M : ℝ) := by exact_mod_cast h
      _ ≤ ((↑(r+M) : ℝ) ^ M) / M.factorial := Nat.choose_le_pow_div _ _
      _ ≤ ((D * M) ^ M) / M.factorial := by push_cast; gcongr
      _ = D ^ M * ((M:ℝ)^M / M.factorial) := by rw [mul_pow,mul_div_assoc]
      _ ≤ D ^ M * Real.exp M := mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp M (Nat.cast_nonneg M) M) (by positivity)
  refine (Real.log_le_log (by positivity : 0 < 2 * (N:ℝ))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_exp,add_assoc]

/-- The slot formula and the number of monotone evaluation vectors
give a logarithmic estimate uniform in the resolution. -/
theorem log_vectors_le (hq : 0 < q / 2^t) (hr : r ≤ slots q t l)
    (hN : N ≤ (r + q / 2^t - 1).choose (q / 2^t - 1)) :
    Real.log (2 * (N:ℝ)) ≤
      16 * ((q / 2^t : ℕ) : ℝ) * ((t:ℝ)+1) * ((l:ℝ)+1) := by
  let M := q / 2^t
  let D := 4 * ((2:ℝ)^l)^2 * ((t:ℝ)+1)^4 * ((l:ℝ)+1)^4
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hq
  have hb : (1:ℝ) ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  have ht : (1:ℝ) ≤ (t:ℝ)+1 := by simp
  have hl : (1:ℝ) ≤ (l:ℝ)+1 := by simp
  have hd : 2 ≤ D := by
    calc
      (2:ℝ) ≤ 4 * (1:ℝ)^2 * 1^4 * 1^4 := by norm_num
      _ ≤ D := by unfold D; gcongr
  have hr' : (r:ℝ) ≤ D / 2 * M := by
    have H : (r:ℝ) ≤ 2 * (M:ℝ) * ((2:ℝ)^l)^2 * ((t:ℝ)+1)^4 * ((l:ℝ)+1)^4 := by
      exact_mod_cast hr
    exact H.trans_eq (by unfold D; ring)
  have he : (r:ℝ) + M ≤ D * M := by nlinarith
  apply (log_histogram hq hN ((by norm_num : (1:ℝ) ≤ 2).trans hd) he).trans
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hD : Real.log D ≤ 3 + 4*(t:ℝ) + 6*l := by
    unfold D
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (t:ℝ)+1),
      Real.log_le_sub_one_of_pos (by positivity : 0 < (l:ℝ)+1),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg l)]
  have he' : Real.log D ≤ 16 * ((t:ℝ)+1) * ((l:ℝ)+1) - 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) l,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) l)]
  change Real.log 2 + M * Real.log D + M ≤ 16 * (M:ℝ) * _ * _
  linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg M)]

def charge (q t l : ℕ) (W : ℝ) :=
  24 * W / ((q:ℝ) * ((t:ℝ)+1) * Real.sqrt ((t:ℝ)+1) *
    ((l:ℝ)+1) * Real.sqrt ((l:ℝ)+1))

private theorem sqrt_log_le (hq : 0 < q / 2^t) (hr : r ≤ slots q t l)
    (hN : N ≤ (r + q / 2^t - 1).choose (q / 2^t - 1)) :
    Real.sqrt (2 * Real.log (2 * (N:ℝ)) / slots q t l) ≤
      4 / ((2:ℝ)^l * ((t:ℝ)+1) * Real.sqrt ((t:ℝ)+1) *
        ((l:ℝ)+1) * Real.sqrt ((l:ℝ)+1)) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have he := log_vectors_le hq hr hN
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg (slots q t l))).trans_eq
  rw [div_pow,mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  unfold slots
  push_cast
  field_simp
  ring

/-- This covers the full list and any shorter list with no more than
the indicated number of monotone evaluation vectors. -/
theorem initialCost_charge (hq : 0 < q / 2^t) (hr : r ≤ slots q t l)
    (hN : N ≤ (r + q / 2^t - 1).choose (q / 2^t - 1)) (hW : 0 ≤ W) :
    initialCost q t l W (2 * (2:ℝ)^l / q) N ≤ charge q t l W := by
  have hq' := hq.trans_le (Nat.div_le_self _ _)
  unfold initialCost charge
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sqrt_log_le hq hr hN) (by positivity : 0 ≤ 2 * (2:ℝ)^l / q))
    (by positivity : 0 ≤ 2 * W)).trans
  field_simp
  linarith

/-- The gap against a continuation chosen after the experiment. -/
theorem observe_initial {X G T : Type} [Fintype G] [Nonempty G]
    {L : Law T} {w : Law X} {F : G → X → ℝ} {A : ℝ} (hs : 0 < slots q t l)
    (hw : w.Normal) (z : T → Fin (slots q t l) → X)
    (hz : ∀ f, L.avg (fun x => f (z x)) = (w.iid (Fin (slots q t l))).avg f)
    (hA : 0 ≤ A) (hF : ∀ g x, |F g x| ≤ A)
    (hN : ∀ x : Fin (slots q t l) → X, (Sample.vectors F x).card ≤ N)
    (hW : 0 ≤ W) (choose : T → G) :
    Sample.Observation L (initialGap q t l W w F z choose) (initialCost q t l W A N) := by
  letI : Nonempty (Fin (slots q t l)) := ⟨⟨0,hs⟩⟩
  have he := Sample.massart_complexity hA hF hN
  rw [Fintype.card_fin] at he
  exact Sample.Observation.start he hW w hw z hz choose (fun _ _ => rfl)


open Finset

def decay (t : ℕ) : ℝ := 1 / (((t:ℝ)+1) * Real.sqrt ((t:ℝ)+1))

@[simp] theorem decay_zero : decay 0 = 1 := by simp [decay]

theorem decay_nonneg (t : ℕ) : 0 ≤ decay t := by unfold decay; positivity

theorem charge_eq (q t l : ℕ) (W : ℝ) :
    charge q t l W = 24 * W / q * decay t * decay l := by
  simp only [decay,charge,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem decay_step (n : ℕ) :
    decay (n+1) ≤ 2 / Real.sqrt ((n:ℝ)+1) - 2 / Real.sqrt (((n+1:ℕ):ℝ)+1) := by
  let a := (n:ℝ) + 1
  let x := Real.sqrt a
  let y := Real.sqrt (a+1)
  have ha : 0 < a := by unfold a; positivity
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have he : (y - x)*(y + x) = 1 := by
    rw [mul_comm,← sq_sub_sq]
    exact sub_eq_iff_eq_add.mpr (by rw [show y^2 = a+1 from Real.sq_sqrt (by positivity),
      show x^2 = a from Real.sq_sqrt ha.le,add_comm])
  have hs : x ≤ 2*(a+1)*(y-x) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < y+x)
    rw [mul_assoc,he,mul_one]
    have hb : x*(y+x) ≤ y*(y+y) := by gcongr
    nlinarith [show y^2 = a+1 from Real.sq_sqrt (by positivity)]
  unfold decay
  rw [Nat.cast_add,Nat.cast_one]
  change 1 / ((a+1) * y) ≤ 2 / x - 2 / y
  field_simp
  nlinarith

theorem sum_decay (d : ℕ) : ∑ t ∈ range d, decay t ≤ 3 := by
  have hh (n : ℕ) : ∑ t ∈ range (n+1), decay t ≤ 3 - 2 / Real.sqrt ((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      linarith [decay_step n]
  cases d with
  | zero => simp
  | succ n => exact (hh n).trans (sub_le_self _ (by positivity))

/-- One start and at most one shortening at each depth, across
all retained bands of one target. -/
theorem sum_charge (q d L : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (∑ l ∈ range L, (charge q 0 l W + ∑ t ∈ range d, charge q t l W)) ≤
      288 * W / q := by
  let c := 24 * W / q
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ = c * (1 + ∑ t ∈ range d, decay t) * (∑ l ∈ range L, decay l) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [charge_eq,decay_zero,mul_one,← sum_mul,← mul_sum]
      unfold c
      ring
    _ ≤ c * (1+3) * 3 := by
      have hs : 0 ≤ ∑ t ∈ range d, decay t := sum_nonneg fun t _ => decay_nonneg t
      have hs' : 0 ≤ ∑ l ∈ range L, decay l := sum_nonneg fun l _ => decay_nonneg l
      gcongr <;> exact sum_decay _
    _ = 288 * W / q := by unfold c; ring

end
end IntervalSums.Upper.NamedKey.GridFit.Lengths

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
local notation "trees" => pick P V k hε hε'

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw

variable {D : Type}
local notation "cat" => Installation.catalogue (plant)
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z D)

open Flow Signed
local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw D
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "savedProbe" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "sourceAt" => packetStart P V hε hε' μ hμ weighted hn α raw (W := D)

variable [Fintype A] [Fintype S] [Fintype D] (x₀ : Word n A)
    (score : Ports.Tuple (Choice P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D) → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw savedProbe x₀ score
local notation "layoutAt" => CatalogueData.layout (cat) trees
local notation "jointAt" => Program.Plan.jointLaw P layoutAt (planAt)

variable (c : PacketKey P V hε hε' μ hμ weighted hn α raw)
    (r : Reserved (distances P V m c.1) (level P V c.1))

set_option quotPrecheck false
local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "marks" => forecastCode P V hε hε' μ hμ weighted hn α c.1 (c.2.2.1,c.2.1) c.2.2.2 r
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1)
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val
local notation "recordAt" => Draw.PairMarked (Option Z) res bandAt

/-- Law of one address, with both address marks computed from
the depth-zero transcript. -/
def initialAddress : Law recordAt := ((sched).address (src c.1) r.val).map marks

local notation "recordLaw" => initialAddress P V hε hε' μ hμ weighted hn weight α raw c r

omit [Fintype A] [Fintype S] in
theorem initialAddress_normal : (recordLaw).Normal :=
  ((sched).group (src c.1) r.val).law_normal _ _

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top

set_option quotPrecheck true

variable {U : Type} [Fintype U] [DecidableEq U]
    {H : Flow.System U (Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D))} {ρ : U → ℝ}
    (p : AcceptedWord P → ℝ)

local notation "table" => signedTuples p jointAt

theorem packet_start_iid (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (f : (Fin (slots res depthAt bandAt) → recordAt) → ℝ) :
    (continued (T := savedTuple) p jointAt keyAt c h).avg (fun x => f (sourceAt c r x.top)) =
    ((recordLaw).iid (Fin (slots res depthAt bandAt))).avg f :=
  Signed.start (T := savedTuple) p jointAt keyAt c h recordLaw (sourceAt c r) hp
    (packet_start_fixed P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score c r live hr) f

variable {G : Type} [Fintype G] [Nonempty G] {A₀ W : ℝ} {N : ℕ}

local notation "gapAt" => Lengths.initialGap res depthAt bandAt
local notation "costAt" => Lengths.initialCost res depthAt bandAt
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c
local notation "hStart" => packet_start_iid P V hε hε' μ hμ weighted hn weight α hk raw
  probe x₀ score c r p

theorem packet_initial_vectors (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hN : ∀ z : Fin (slots res depthAt bandAt) → recordAt, (Flow.Sample.vectors F z).card ≤ N)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W recordLaw F arrayAt choose) (costAt W A₀ N) :=
  Lengths.observe_initial (Lengths.positive r.property.1 _)
    (initialAddress_normal P V hε hε' μ hμ weighted hn weight α raw c r)
    arrayAt (hStart h hp live hr) hA hF hN hW choose

theorem packet_initial (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W recordLaw F arrayAt choose)
      (costAt W A₀ (Fintype.card G)) := by
  apply packet_initial_vectors P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    c r p h hp live hr F hA hF _ hW choose
  exact fun _ => Finset.card_image_le.trans_eq (Finset.card_univ)

set_option quotPrecheck false
local notation "rangeAt" => res / 2^depthAt
local notation "sizeAt" => slots res depthAt bandAt
local notation "amp" => 2 * (2:ℝ)^bandAt / res
local notation "countAt" => (sizeAt + rangeAt - 1).choose (rangeAt - 1)

set_option quotPrecheck true

theorem packet_initial_monotone {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W recordLaw F arrayAt choose)
        (costAt W amp countAt) ∧
      costAt W amp countAt ≤ Lengths.charge res depthAt bandAt W := by
  have hm : 0 < rangeAt :=
    Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) r.property.1) (Nat.two_pow_pos _)
  have hc := Lengths.initialCost_charge (q := res) (t := depthAt) (l := bandAt)
    hm le_rfl le_rfl hW
  refine ⟨?_,hc⟩
  apply packet_initial_vectors P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    c r p h hp live hr F (by positivity) hF _ hW choose
  simpa only [Fintype.card_fin] using
    Flow.Sample.monotone_vectors (I := Fin sizeAt) hm pos label hmono heval

theorem packet_initial_bound (h : H.Feasible ρ table)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W recordLaw F arrayAt choose x|) ≤
      costAt W A₀ (Fintype.card G) := by
  rcases (fiber_nonneg h keyAt c).eq_or_lt with hz|hp
  · rw [continued,Law.bind_avg,fiber_avg,← hz,div_zero]
    unfold Lengths.initialCost
    positivity
  exact (packet_initial P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score c r p
    h hp live hr F hA hF hW choose).bound (fiber_graft_normal h keyAt c hp)

theorem packet_initial_charge {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W recordLaw F arrayAt choose x|) ≤
      Lengths.charge res depthAt bandAt W := by
  rcases (fiber_nonneg h keyAt c).eq_or_lt with hz|hp
  · rw [continued,Law.bind_avg,fiber_avg,← hz,div_zero]
    unfold Lengths.charge
    positivity
  obtain ⟨ho,hc⟩ := packet_initial_monotone P V hε hε' μ hμ weighted hn weight α hk raw
    probe x₀ score c r p h hp live hr F hF pos label hmono heval hW choose
  exact (ho.bound (fiber_graft_normal h keyAt c hp)).trans hc

end
end IntervalSums.TurnRead.Physical
