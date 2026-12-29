/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ShortHeaderSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A unique header at a physical reference cut

Near the origin, subtraction of two on the naturals can identify
several displacements. Round the displacement up to the smallest one
that avoids truncation. This leaves the decoded header unchanged and
makes its code recoverable from that header and the reference alone.
-/
namespace IntervalSums.Upper.ShortHeader
noncomputable section

variable {n m P : ℕ}

def shiftAt (v : ℝ) (f : ℕ) := ⌊v / 2^f⌋₊

def normalized (v : ℝ) (w : Code n m P) : Code n m P :=
  let j := w.2.2.1
  let r := shiftAt v w.2.1.2.val
  (w.1,w.2.1,⟨max j.val (2-r),by omega⟩,w.2.2.2)

theorem normalized_decode (v : ℝ) (w : Code n m P) :
    decode (normalized v w) v = decode w v := by
  have he (r j : ℕ) : r + max j (2-r) - 2 = r + j - 2 := by omega
  simp only [decode,normalized,shiftAt,he]

private def putFin (N : ℕ) (h : 0 < N) (i : ℕ) : Fin N :=
  ⟨i % N,Nat.mod_lt _ h⟩

private theorem putFin_val {N : ℕ} (h : 0 < N) (i : Fin N) :
    putFin N h i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def recover (n P : ℕ) (v : ℝ) (u : View m) : Code n m P :=
  let f := putFin (Packets.digits n) (Nat.succ_pos _)
  let r := shiftAt u.origin u.common + 2 - shiftAt v u.common
  let cell (l : ℝ) := putFin (2 ^ budget m P) (Nat.two_pow_pos _)
    ⌊(l-u.origin) / mesh P u.tag (2^u.common)⌋₊
  (u.tag,(f u.own,f u.common),putFin 5 (by decide) r,cell u.first.lo,cell u.last.lo)

private theorem origin_shift (i f : ℕ) : shiftAt ((i:ℝ) * 2^f) f = i := by
  rw [shiftAt,mul_div_cancel_right₀ _ (by positivity),Nat.floor_natCast]

private theorem cell_shift (o g : ℝ) (hg : 0 < g) (i : ℕ) :
    ⌊(o + i*g - o)/g⌋₊ = i := by
  rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hg.ne',Nat.floor_natCast]

theorem recover_decode (v : ℝ) (w : Code n m P) :
    recover n P v (decode w v) = normalized v w := by
  simp only [recover,decode,putFin_val,origin_shift,cell_shift _ _ (mesh_pos ..)]
  unfold normalized
  dsimp only
  congr 3
  apply Fin.ext
  unfold putFin shiftAt
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end
end IntervalSums.Upper.ShortHeader

namespace IntervalSums.Upper.ShortHeader

variable {m : ℕ}

def makeCode (n P : ℕ) (tag : Tag m) (own common r i j : ℕ) : Code n m P :=
  let f := putFin (Packets.digits n) (Nat.succ_pos _)
  let cell := putFin (2 ^ budget m P) (Nat.two_pow_pos _)
  (tag,(f own,f common),putFin 5 (by decide) r,cell i,cell j)

theorem recover_absolute (n P : ℕ) (tag : Tag m) (v l r span : ℝ) :
    recover n P v (absolute P tag l r span) =
      let f := Grid.exponent span
      let g := Grid.width span
      let o := Grid.origin g l
      let h := mesh P tag g
      makeCode n P tag (Grid.exponent (r-l)) f (shiftAt l f + 2 - shiftAt v f)
        (Grid.cell o h l) (Grid.cell o h r) := by
  simp only [recover,absolute,boundary,makeCode,Grid.rounded,Grid.origin,Grid.width,
    origin_shift,cell_shift _ _ (mesh_pos ..)]
  rfl

end IntervalSums.Upper.ShortHeader
