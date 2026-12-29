/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceTurn
public import IntervalSums.CatalogueLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting the ordinary indices and directional slacks

For long words the resolutions used for the ranks and grids are
polynomial in the input parameter. This also pays for remembering
m + cap m recent turns. The estimates allow arbitrary finite
alphabets and state sets.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Size
open Classical Finset Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {N n m a : ℕ} {S A I Z : Type} [Fintype I] [Fintype S] [Fintype A]
    {X : Instance n A S I Z} {ε Q : ℝ} (V : Scale.Reduction n (Scale.scales X) ε)

def memory (m : ℕ) := m + Full.cap m

private theorem next {x d : ℕ} (hN : 2 ≤ N) (hx : x ≤ N^d) : x+1 ≤ N^(d+1) := by
  rw [pow_succ]
  have hp := Nat.pow_pos (by omega : 0 < N) (n := d)
  exact le_trans (by omega : x+1 ≤ N^d * 2) (Nat.mul_le_mul_left _ hN)

private theorem add {x y d : ℕ} (hN : 2 ≤ N) (hx : x ≤ N^d) (hy : y ≤ N^d) :
    x+y ≤ N^(d+1) := by
  rw [pow_succ]
  exact le_trans (by omega : x+y ≤ N^d * 2) (Nat.mul_le_mul_left _ hN)

theorem grid (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hQN : Q ≤ N) :
    2^height a Q ≤ N^(a+2) := by
  have he : (2:ℕ)^height a Q ≤ 2^(a+1)*N := by
    exact_mod_cast ((height_bounds a hQ).2.1.trans
      (mul_le_mul_of_nonneg_left hQN (by positivity : 0 ≤ (2:ℝ)^(a+1))))
  rw [show a+2 = (a+1)+1 by rfl,pow_succ N (a+1)]
  exact he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _))

theorem turns (hN : 32 ≤ N) (hm : 2^m ≤ N^(a+2)) :
    2^memory m + 1 ≤ N^(3*(a+2)+2) := by
  apply next (by omega : 2 ≤ N)
  have he : (2:ℕ)^memory m = (2^m)^3 * 4 := by
    rw [memory,Full.cap,show m+2*(m+1) = m*3+2 by omega,pow_add,pow_mul]
    rfl
  rw [he,pow_succ N (3*(a+2)),Nat.mul_comm 3, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hm _) (by omega)

omit [Fintype S] [Fintype A] in
theorem depth (hN : 32 ≤ N) (hn : n+2 ≤ N) (hi : Fintype.card I ≤ N)
    (he : 0 < ε) (hε : 1/ε ≤ N) : V.H+2 ≤ N^5 := by
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have hc : ⌈8 * (n:ℝ) / ε⌉₊ ≤ N^3 := by
    rw [Nat.ceil_le]
    push_cast
    rw [show 8*(n:ℝ)/ε = 8*n*(1/ε) by ring,pow_succ,sq]
    have h₈ : (8:ℝ) ≤ N := by exact_mod_cast (by omega : 8 ≤ N)
    exact mul_le_mul (mul_le_mul h₈ hn' (by positivity) (by positivity)) hε
      (by positivity) (by positivity)
  have hd : Nat.clog 2 ⌈8 * (n:ℝ) / ε⌉₊ ≤ N^3 :=
    Nat.clog_le_of_le_pow (hc.trans Nat.lt_two_pow_self.le)
  have hs : (Scale.scales X).card ≤ N :=
    card_image_le.trans (by simpa using hi)
  have hl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine (Nat.add_le_add_right V.short 2).trans ?_
  unfold Scale.height
  rw [Nat.add_right_comm]
  apply add (d := 4) (by omega : 2 ≤ N)
  · exact (by omega : Nat.clog 2 n + 2 ≤ N).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  rw [pow_succ' N 3]
  exact Nat.mul_le_mul hs hd

def degree (a : ℕ) := 74 + (3*(a+2)+2)*3

theorem ordinary (hN : 32 ≤ N) (hn : n+2 ≤ N) (hi : Fintype.card I ≤ N)
    (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (he : 0 < ε) (he' : ε ≤ 1) (hε : 1/ε ≤ N) (hm : 2^m ≤ N^(a+2)) :
    Fintype.card (TurnRead.Choice X V (memory m)) ≤ N^degree a := by
  have hh := depth V hN hn hi he hε
  have hd : 2^Scale.digits ε ≤ N^2 := by
    have hh' : (32:ℝ) ≤ N := by exact_mod_cast hN
    have hu := (Scale.digits_bound he he').le
    rw [show (32:ℝ)/ε = 32 * (1/ε) by ring] at hu
    have := hu.trans (mul_le_mul hh' hε (by positivity) (by positivity))
    rw [sq]
    exact_mod_cast this
  have h₂ : 2 ≤ N := by omega
  have hb : Ordinary.stateBound n V.H (Scale.digits ε) (Fintype.card S) ≤ N^23 := by
    apply le_trans (b := N^5 * N^2 * N^2 * (N^5*N^2)^2)
    · unfold Ordinary.stateBound
      have hh' : n+1 ≤ N := by omega
      gcongr
    exact le_of_eq (by ring)
  have hc : n * Fintype.card A + 3 ≤ N^3 := by
    apply add (d := 2) h₂
    · rw [sq]
      exact Nat.mul_le_mul (by omega) ha
    exact (by omega : 3 ≤ N).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  let b := Ordinary.stateBound n V.H (Scale.digits ε) (Fintype.card S)
  have ht : b * (b+1)+1 ≤ N^48 := by
    apply next (d := 47) h₂
    rw [show 47 = 23+24 by decide,pow_add]
    exact Nat.mul_le_mul hb (next h₂ hb)
  refine (TurnRead.count (memory m) (Scale.digits_pos he he')).trans ?_
  have hi' : Ordinary.tupleBound n V.H (Scale.digits ε) (Fintype.card S) (Fintype.card A)
      ≤ N^74 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hb hc) ht).trans ?_
    exact le_of_eq (by ring)
  rw [degree,pow_add N 74,pow_mul N _ 3]
  exact Nat.mul_le_mul hi' (Nat.pow_le_pow_left (turns hN hm) 3)


private theorem extra {z : ℕ} (hN : 32 ≤ N) (hz : z ≤ N) (hm : 2^m ≤ N^(a+2)) :
    z * (2 * Full.cap m) ≤ N^degree a := by
  have hh : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have hc : 2*Full.cap m ≤ N^(a+3) := by
    rw [Full.cap,show 2*(2*(m+1)) = (m+1)*4 by ring,pow_succ N (a+2)]
    exact Nat.mul_le_mul (hh.trans hm) (by omega)
  refine (Nat.mul_le_mul hz hc).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by unfold degree; omega)

/-- This counts all nonnegativity inequalities of the signed formulation,
including the directional slacks. It does not assert an error bound. -/
def ProgramBound (a e : ℕ) (r : ℕ → ℕ) : Prop :=
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (X : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales X) ε)
      (B : Layout n (height a Q) (moment p n Q) (r (height a Q)) e (AcceptedWord X × Fin (2^V.H))
        (TurnRead.Choice X V (memory (height a Q)))),
      32 ≤ N → 2 ≤ n → n+2 ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 0 < ε → ε ≤ 1 → 1/ε ≤ N →
      1 ≤ Q → Q ≤ N → beta p n Q ≤ Real.sqrt Q →
      (Fintype.card (Program.Column X B) : ℝ) ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^(C + degree a + 1)

theorem inequalities_of_bound {a e : ℕ} {r : ℕ → ℕ} (hb : Layout.Bound a e r) :
    ProgramBound a e r := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ X V B hN hn hn' hi hs ha hz he he' hε hQ hQN hβ
  have hm := grid (a := a) (by omega : 2 ≤ N) hQ hQN
  have hv := ordinary V hN hn' hi hs ha he he' hε hm
  let W := (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q)))
  have hn₂ : (2:ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hc : 1 ≤ W := by
    have hh : 1 ≤ logTwo (2 + beta p n Q) := rate_one p n (by linarith)
    exact Real.one_le_rpow (by norm_num)
      (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith)))
  have hb : (Nat.card B.Column : ℝ) ≤ W * (N:ℝ)^(C + degree a) := by
    refine (hC p n N Q hn (by omega) hQ hβ _ _ B).trans ?_
    rw [pow_add]
    change _ * (W * _) ≤ _
    rw [← mul_assoc W,mul_comm (W * _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity)
  have hx : ((Fintype.card Z * (2 * Full.cap (height a Q)) : ℕ) : ℝ) ≤
      W * (N:ℝ)^(C + degree a) := by
    have h := extra hN hz hm
    refine le_trans (b := (N:ℝ)^(degree a)) (by exact_mod_cast h) ?_
    rw [pow_add,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc
      (one_le_pow₀ (by linarith)))
  rw [Program.inequalities,Nat.cast_add,pow_succ (N:ℝ) (C + degree a),← mul_assoc (2^((C:ℝ) * (Q * logTwo (2 + beta p n Q))))]
  refine (add_le_add hb hx).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hn₂ (by positivity)

theorem inequalities (a r e : ℕ) : ProgramBound a e (fun _ => r) :=
  inequalities_of_bound (Layout.size a r e)

end
end IntervalSums.Upper.NamedKey.GridFit.Size
