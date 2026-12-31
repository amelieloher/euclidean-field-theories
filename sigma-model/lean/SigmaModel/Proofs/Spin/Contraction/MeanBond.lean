module

public import SigmaModel.Proofs.Spin.Contraction.RowMass
public import SigmaModel.Proofs.Spin.Contraction.WindowChords
public import SigmaModel.Proofs.Spin.Contraction.InteriorLift
public import SigmaModel.Proofs.Spin.Contraction.OutputWeights

/-!
# Local mean increments for the Gaussian tail

L3332 and L3445. Recenter the output chart field at the ancestor of the
fine bond. A mass-one row annihilates that constant. The good output
chords and the interior lift bound yield the local quadratic weight.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- A nonzero periodic square displacement has length at least one. -/
theorem square_dist_one_le {m : ℕ} [NeZero m] (a b : Site m m) (h : a ≠ b) :
    1 ≤ (Periods.square m m).dist a b := by
  rw [square_dist_eq_lift]
  have he : (Periods.square m m).lift (b - a) ≠ 0 := by
    intro ht
    have H := congrArg (Periods.square m m).proj ht
    rw [(Periods.square m m).proj_lift, map_zero] at H
    exact h (sub_eq_zero.mp H).symm
  simpa only [sub_zero] using SpinCutoffBounds.one_le_distance (y := 0) he

/-- The recentered output tangent field has a quadratic bound at every interior block. -/
theorem output_local_quadratic_weight {m : ℕ} [NeZero m] {n r : ℕ} (O : Lattice)
    (q : Config (spinWindow O r) n) {b g : ℝ} (hg : 0 < g) (hq : spinGood b 3 q)
    (e : Sph n) (atOut : Site m m → spinWindow O r)
    (hAt : ∀ y, (atOut y).1 = O + (Periods.square m m).lift y)
    (x : Site m m)
    (hx : ∀ i : Fin 2, |(((Periods.square m m).lift x) i : ℝ)| ≤ (m : ℝ) / 4)
    (y : Site m m) :
    let w := fun z => g⁻¹ • spinProj (e : Amb n) (q (atOut z) : Amb n)
    ‖w y - w x‖ ≤ (18 * spinNoise b / g * Real.log b ^ 2) *
      (Periods.square m m).dist x y ^ 2 := by
  intro w
  have hp : spinProj (e : Amb n) (q (atOut y) : Amb n) -
      spinProj (e : Amb n) (q (atOut x) : Amb n) =
      spinProj (e : Amb n) ((q (atOut y) : Amb n) - q (atOut x)) := by
    simp only [spinProj, inner_sub_right, sub_smul]
    abel
  change ‖g⁻¹ • spinProj (e : Amb n) (q (atOut y) : Amb n) -
    g⁻¹ • spinProj (e : Amb n) (q (atOut x) : Amb n)‖ ≤ _
  rw [← smul_sub, hp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
  have hch := window_chord_pair q hq (atOut x) (atOut y)
  rw [hAt, hAt, add_sub_add_left_eq_sub] at hch
  have hd := interior_lift_distance x y hx
  have hnoise : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have H := ((spinProj_norm_le e _).trans hch).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hg.le)).trans ?_
  by_cases hy : y = x
  · subst y
    rw [square_dist_eq_lift, sub_self]
    simp [Periods.square, euclNorm]
  have hh := square_dist_one_le x y (Ne.symm hy)
  have hp' : (Periods.square m m).dist x y ≤ (Periods.square m m).dist x y ^ 2 := by
    nlinarith only [hh]
  calc
    _ = (18 * spinNoise b / g * Real.log b ^ 2) * (Periods.square m m).dist x y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp' (by positivity)

/-- The local prediction mean difference is bounded by the recentered
quadratic output weight. -/
theorem mean_bond_of_row_bounds {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    {n : ℕ} (Q : Periods Y) (block : X → Y)
    (k : X → Y → ℝ) (w : Y → Amb n) (x x' : X) {B L C : ℝ}
    (hC : 0 < C) (hm : ∀ u, ∑ y, k u y = 1)
    (hrow : ∀ v : Y → Amb n, (∀ y, ‖v y‖ ≤ Q.dist (block x) y ^ 2) →
      ‖(∑ y, k x' y • v y) - ∑ y, k x y • v y‖ ≤ B / L)
    (hw : ∀ y, ‖w y - w (block x)‖ ≤ C * Q.dist (block x) y ^ 2) :
    ‖(∑ y, k x' y • w y) - ∑ y, k x y • w y‖ ≤ C * (B / L) := by
  let v := fun y => C⁻¹ • (w y - w (block x))
  have hv (y : Y) : ‖v y‖ ≤ Q.dist (block x) y ^ 2 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hw y)
  have hrow' := hrow v hv
  rw [row_difference_center _ _ (hm x') (hm x) w (w (block x))]
  have he (y : Y) : w y - w (block x) = C • v y := by
    simp only [v, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
  have hsum (z : X) :
      (∑ y, k z y • (w y - w (block x))) = C • ∑ y, k z y • v y := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [he, smul_comm (k z y) C]
  rw [hsum, hsum, ← smul_sub, norm_smul, Real.norm_of_nonneg hC.le]
  exact mul_le_mul_of_nonneg_left hrow' hC.le

end SigmaModel.SpinContraction
