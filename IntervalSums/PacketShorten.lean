/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketDiscard
public import IntervalSums.PacketInitial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cost of shortening a packet list

At a split the retained length is the smaller of the two consecutive
list lengths. There is no charge if all slots are retained. For a strict
shortening the sign estimate uses the smaller of the two groups. We keep
the factor contributed by the discarded fraction, so even a short
discarded tail can be bounded in terms of the full length.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Lengths
open Classical Flow Flow.Sample
noncomputable section

def shortenSample (q t l : ℕ) :=
  min (copies q t l) (slots q t l - copies q t l)

def shortenCost (q t l : ℕ) (W A : ℝ) (N : ℕ) :=
  if copies q t l < slots q t l then
    2 * W * (1 - (copies q t l : ℝ) / slots q t l) *
      (A * Real.sqrt (2 * Real.log (2 * N) / shortenSample q t l))
  else 0

def shortenGap (q t l : ℕ) {Y X G : Type} (W : ℝ)
    (F : G → X → ℝ) (z : Y → Fin (slots q t l) → X) (choose : Y → G) (a : Y) :=
  W * ((Law.uniform (Chosen q t l)).avg
    (fun b => F (choose a) (z a (order q t l (.inl b)))) -
      (Law.uniform (Fin (slots q t l))).avg (fun j => F (choose a) (z a j)))

variable {q t l : ℕ} {Y X G : Type} {W A : ℝ} {N : ℕ}
    {L : Law Y} {z : Y → Fin (slots q t l) → X}

theorem shortenSample_le (q t l : ℕ) : shortenSample q t l ≤ slots q t l :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem shortenGap_zero (h : slots q t l ≤ copies q t l)
    (F : G → X → ℝ) (choose : Y → G) (a : Y) :
    shortenGap q t l W F z choose a = 0 := by
  let f : Chosen q t l → Fin (slots q t l) := fun b => order q t l (.inl b)
  have he : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · exact fun _ _ he => Sum.inl.inj ((order q t l).injective he)
    · rw [Fintype.card_fin,Fintype.card_fin]
      exact le_antisymm (min_le_left _ _) h
  let e := Equiv.ofBijective f he
  let g := fun j => F (choose a) (z a j)
  have hg : (Law.uniform (Chosen q t l)).avg (fun i => g (e i)) =
      (Law.uniform (Fin (slots q t l))).avg g := by
    rw [Law.uniform_avg,Law.uniform_avg,Fintype.card_congr e,Equiv.sum_comp e g]
  exact mul_eq_zero_of_right W (sub_eq_zero.mpr hg)

theorem shorten_vectors [Fintype G] [Nonempty G]
    (hs : Exchangeable L z) (hc : 0 < copies q t l) (F : G → X → ℝ)
    (hA : 0 ≤ A) (hF : ∀ g x, |F g x| ≤ A) (hW : 0 ≤ W)
    (hN : ∀ x : Fin (shortenSample q t l) → X, (vectors F x).card ≤ N)
    (choose : Y → G) :
    Observation L (shortenGap q t l W F z choose) (shortenCost q t l W A N) := by
  unfold shortenCost
  split
  next h =>
    let J := Fin (shortenSample q t l)
    have hd := Nat.sub_pos_of_lt h
    letI : Nonempty (Chosen q t l) := ⟨⟨0,hc⟩⟩
    letI : Nonempty (Fresh q t l) := ⟨⟨0,hd⟩⟩
    letI : Nonempty J := ⟨⟨0,lt_min hc hd⟩⟩
    letI : Nonempty (J ↪ Chosen q t l) := ⟨Fin.castLEEmb (min_le_left _ _)⟩
    letI : Nonempty (J ↪ Fresh q t l) := ⟨Fin.castLEEmb (min_le_right _ _)⟩
    have H := hs.observe_discard (order q t l) (massart_complexity hA hF hN) hW choose
    simpa only [Chosen,Fintype.card_fin,shortenGap] using! H
  next h =>
    exact .exact fun _ _ => shortenGap_zero (le_of_not_gt h) F choose _

theorem copies_half {d : ℕ} (ht : t < d) (l : ℕ) :
    slots (2^d) t l ≤ copies (2^d) t l * 2 := by
  have he : 2^d / 2^t = (2^d / 2^(t+1) : ℕ) * 2 := by
    have H (i : ℕ) (hi : i ≤ d) : (2^d / 2^i : ℕ) = 2^(d-i) := by
      exact Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos i) (Nat.pow_sub_mul_pow _ hi).symm
    rw [H t ht.le,H (t+1) ht,← pow_succ,show d-(t+1)+1 = d-t by omega]
  have h : slots (2^d) t l ≤ slots (2^d) (t+1) l * 2 := by
    unfold slots
    rw [he]
    calc
      _ ≤ 2 * (2^d / 2^(t+1) * 2) * (2^l)^2 * (t+1+1)^4 * (l+1)^4 := by gcongr; omega
      _ = _ := by ring
  unfold copies
  omega

private theorem fraction_sqrt {k b x : ℝ} (h : b < k) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (1 - b/k) * Real.sqrt (x/(k-b)) ≤ Real.sqrt (x/k) := by
  have hk := hb.trans_lt h
  have hd := sub_pos.mpr h
  rw [show 1 - b/k = (k-b)/k by field_simp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

theorem shortenCost_le {d : ℕ} (ht : t < d) (l : ℕ) (hW : 0 ≤ W) (hA : 0 ≤ A) (N : ℕ) :
    shortenCost (2^d) t l W A N ≤
      2 * W * (A * Real.sqrt (2 * Real.log (2 * N) / slots (2^d) t l)) := by
  unfold shortenCost
  split
  next h =>
    let k := slots (2^d) t l
    let b := copies (2^d) t l
    have hs : shortenSample (2^d) t l = k - b := by
      have hh := copies_half ht l
      exact min_eq_right (by omega)
    have hx : 0 ≤ 2 * Real.log (2 * (N : ℝ)) := by
      rcases Nat.eq_zero_or_pos N with hN|hN
      · simp [hN]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega)))
    rw [hs,Nat.cast_sub h.le]
    have H := fraction_sqrt (Nat.cast_lt.mpr h) (Nat.cast_nonneg _) hx
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hA)
      (mul_nonneg (by norm_num) hW))
    exact le_of_eq (by ring)
  next => positivity

theorem shortenCost_nonneg (q t l : ℕ) (hW : 0 ≤ W) (hA : 0 ≤ A) (N : ℕ) :
    0 ≤ shortenCost q t l W A N := by
  unfold shortenCost
  split
  next h =>
    have hk : (0 : ℝ) < slots q t l := by exact_mod_cast (Nat.zero_le _).trans_lt h
    have hu := sub_nonneg.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr h.le) hk.le)
    positivity
  next => exact le_rfl

theorem shortenCost_charge {d : ℕ} (ht : t < d) (l : ℕ)
    (hN : N ≤ (shortenSample (2^d) t l + (2^d / 2^t : ℕ) - 1).choose (2^d / 2^t - 1))
    (hW : 0 ≤ W) :
    shortenCost (2^d) t l W (2 * (2:ℝ)^l / (↑(2^d : ℕ) : ℝ)) N ≤ charge (2^d) t l W :=
  (shortenCost_le ht l hW (by positivity) N).trans
    (initialCost_charge (Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) ht.le)
      (Nat.two_pow_pos t)) (shortenSample_le _ _ l) hN hW)

end
end IntervalSums.Upper.NamedKey.GridFit.Lengths

namespace IntervalSums.Signed
open Flow Flow.System

/-- At zero mass the unnormalized integral is zero. At positive mass
the grafted law is normalized and the observation controls its error. -/
theorem continued_observation {Ω T S D : Type} [Fintype Ω] [Fintype T] [DecidableEq T]
    [DecidableEq D] (p : Ω → ℝ) (L : Ω → Law (Flow.Tree T)) (key : T → D) (b : D)
    {G : System S T} [Fintype S] [DecidableEq S] {ρ : S → ℝ}
    (h : G.Feasible ρ (signedTuples p L)) {Y : Flow.Tree T → ℝ} {cost : ℝ}
    (ho : Sample.Observation (continued p L key b h) Y cost) (hc : 0 ≤ cost) :
    (continued p L key b h).avg (fun x => |Y x|) ≤ cost := by
  rcases (fiber_nonneg h key b).eq_or_lt with hz|hp
  · rw [continued,Law.bind_avg,fiber_avg,← hz,div_zero]
    exact hc
  exact ho.bound (fiber_graft_normal h key b hp)

end IntervalSums.Signed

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
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw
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

open Flow.Sample

set_option quotPrecheck false
local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val
local notation "recordAt" => Draw.PairMarked (Option Z) res bandAt

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top

set_option quotPrecheck true

variable {U : Type} [Fintype U] [DecidableEq U]
    {H : Flow.System U (Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw D))} {ρ : U → ℝ}
    (p : AcceptedWord P → ℝ)

local notation "table" => signedTuples p jointAt

variable {G : Type} [Fintype G] [Nonempty G] {A₀ W : ℝ} {N : ℕ}

local notation "gapAt" => Lengths.shortenGap res depthAt bandAt
local notation "costAt" => Lengths.shortenCost res depthAt bandAt
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c

theorem packet_shorten_vectors (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hN : ∀ z : Fin (Lengths.shortenSample res depthAt bandAt) → recordAt, (Flow.Sample.vectors F z).card ≤ N)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W F arrayAt choose) (costAt W A₀ N) :=
  Lengths.shorten_vectors (packet_discard P V hε hε' μ hμ weighted hn weight α hk raw
    probe x₀ score c r p h) (Lengths.copied hr bandAt) F hA hF hW hN choose

theorem packet_shorten (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W F arrayAt choose)
      (costAt W A₀ (Fintype.card G)) := by
  apply packet_shorten_vectors P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    c r p h hr F hA hF _ hW choose
  exact fun _ => Finset.card_image_le.trans_eq (Finset.card_univ)

set_option quotPrecheck false
local notation "rangeAt" => res / 2^depthAt
local notation "sizeAt" => Lengths.shortenSample res depthAt bandAt
local notation "amp" => 2 * (2:ℝ)^bandAt / res
local notation "countAt" => (sizeAt + rangeAt - 1).choose (rangeAt - 1)

set_option quotPrecheck true

theorem packet_shorten_monotone {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W F arrayAt choose)
        (costAt W amp countAt) ∧
      costAt W amp countAt ≤ Lengths.charge res depthAt bandAt W := by
  have hm : 0 < rangeAt :=
    Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) r.property.1) (Nat.two_pow_pos _)
  have hc := Lengths.shortenCost_charge (N := countAt) hr bandAt le_rfl hW
  refine ⟨?_,hc⟩
  apply packet_shorten_vectors P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    c r p h hr F (by positivity) hF _ hW choose
  simpa only [Fintype.card_fin] using
    Flow.Sample.monotone_vectors (I := Fin sizeAt) hm pos label hmono heval

theorem packet_shorten_bound (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W F arrayAt choose x|) ≤ costAt W A₀ (Fintype.card G) :=
  continued_observation (T := savedTuple) p jointAt keyAt c h
    (packet_shorten P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score c r p h
      hr F hA hF hW choose)
    (Lengths.shortenCost_nonneg _ _ _ hW hA _)

theorem packet_shorten_charge {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W F arrayAt choose x|) ≤ Lengths.charge res depthAt bandAt W := by
  obtain ⟨ho,hc⟩ := packet_shorten_monotone P V hε hε' μ hμ weighted hn weight α hk raw
    probe x₀ score c r p h hr F hF pos label hmono heval hW choose
  exact (continued_observation (T := savedTuple) p jointAt keyAt c h ho
    (Lengths.shortenCost_nonneg _ _ _ hW (by positivity) _)).trans hc

end
end IntervalSums.TurnRead.Physical
