/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.StartPath
public import IntervalSums.GridWatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single forecast for every sample of a local header

Read a fixed slot of the verification transcript. It agrees with the
entire proxy vector of the indicated grid, including a padded side.
The slot, projection and policy are fixed independently of the sample.
-/
namespace IntervalSums.RankData.Cuts
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P L : ℕ} {C : Cuts} {Ω I B : Type} [Fintype I]
    (node : Ω → Option (Realized n H m u C))
    (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (k : Distance m) (j : Role m) (a : Bool) (hj : j.1.val = 0)
    (i : ℕ) (hi : i ∈ r.X.occupied (u+j.1.val))
    (he : indicates j.2.1 a i (r.x/2^j.1.val))
    (z : r.X.Paths m u r.x)
    (hz : StartPath r (distance k u j a) j a i hi he z)

include hr hw hj hz in
theorem start_policy (α : I → ℝ) :
    pathPolicy (placement node d hn) w d u α (Paths.slot colors z) =
      searchAt d u (offers (placement node d hn) w u k) α j a := by
  rw [pathPolicy_eq node d hn r hr w hw α z,grid_search node d hn r hr w hw k j a α i hi he]
  rw [hz.level,hz.direction,hz.source,hz.target,hz.distance,show u+j.1.val = u by omega]

include hr hw hj hz in
theorem start_point :
    let loc := Paths.slot colors z
    HEq (((placement node d hn).data w loc.1 (Route.source loc.2)).point ω)
      (((placement node d hn).data w (paddedColors (j.2.1,a)) (grid j (distance k u j a))).point ω) := by
  have hh : levelAt u (Route.source (Paths.slot colors z).2) = u+j.1.val := by rw [hz.level,hj,Nat.add_zero]
  let b := gridBlock r.cuts r.occ (distance k u j a) j.1 i hi (near he) a
  exact (heq_of_eq (path_point node d hn r hr w hw z)).trans
    ((same_origin d w.2 (pathBlock colors r.cuts z) b hz.distance hh hz.source hz.target).trans
      (heq_of_eq (grid_point node d hn r hr w hw _ j a i hi he).symm))

include hr hw hj hi he in
theorem start_vector
    (hk : i ≠ r.x → (∀ t, t < (distance k u j a).val → i/2^t ≠ r.x/2^t) ∧
      i/2^(distance k u j a).val = r.x/2^(distance k u j a).val)
    (α : I → ℝ) (turn : B → Fin (2^L)) (b : B) :
    let p := placement node d hn
    let D := monitor p w d u α turn b
    let f := distance k u j a
    D.forecastAt (startSlot f j a) f (D.actual ω) =
      (p.data w (paddedColors (j.2.1,a)) (grid j f)).vector
        (searchAt d u (offers p w u k) α j a) ω := by
  intro p D f
  obtain ⟨y,hy⟩ := start_path r f j a hj i hi he hk
  let loc : {s // Placement.enabled w.1 s} :=
    ⟨Paths.slot colors y,enabled node d hn r hr w hw y⟩
  exact D.forecastAt_actual (startSlot f j a) f
    (p.data w (paddedColors (j.2.1,a)) (grid j f))
    (searchAt d u (offers p w u k) α j a) ω loc hy.slot hy.distance (hy.full turn b)
    (start_point node d hn r hr w hw k j a hj i hi he y hy)
    (start_policy node d hn r hr w hw k j a hj i hi he y hy α)

end
end IntervalSums.RankData.Cuts
