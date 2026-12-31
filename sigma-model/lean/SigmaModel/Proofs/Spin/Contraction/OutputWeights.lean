module

public import SigmaModel.Proofs.Spin.Contraction.Velocity
public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff

/-!
# Quadratic output weights

L3439 and L3443. Both output velocities and output tangent coordinates
are bounded by the weights appropriate to the folded prediction rows.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped ENNReal RealInnerProductSpace

/-- Orthogonal projection contracts the ambient norm. -/
theorem spinProj_norm_le {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖spinProj (e : Amb n) v‖ ≤ ‖v‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have h : ‖spinProj (e : Amb n) v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ (e : Amb n) v ^ 2 := by
    rw [spinProj, norm_sub_sq_real, real_inner_smul_right, real_inner_comm v (e : Amb n),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, one_pow, mul_one]
    ring
  nlinarith only [h, sq_nonneg (inner ℝ (e : Amb n) v),
    norm_nonneg (spinProj (e : Amb n) v), norm_nonneg v]

/-- Projection of a sphere point is bounded by its chord from the pole. -/
theorem spinProj_chord_le {n : ℕ} (e q : Sph n) :
    ‖spinProj (e : Amb n) (q : Amb n)‖ ≤ ‖(q : Amb n) - e‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have h : spinProj (e : Amb n) (q : Amb n) =
      spinProj (e : Amb n) ((q : Amb n) - e) := by
    simp only [spinProj, inner_sub_right, real_inner_self_eq_norm_sq, he, one_pow, sub_smul,
      one_smul]
    abel
  rw [h]
  exact spinProj_norm_le e _

private theorem spinSize_sup_finite {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ)
    (q : Config S n) :
    (⨆ y : {y : S // y ≠ o}, ENNReal.ofReal (‖(q y.1 : Amb n) - q o‖ /
      (J * spinNoise b * euclNorm (y.1.1 - o.1) ^ 2))) ≠ ⊤ :=
  iSup_ne_top fun _ => ENNReal.ofReal_ne_top

/-- The exact size minus one bounds every centered quadratic chord quotient. -/
theorem spinSize_chord_weight {S : Finset Lattice} {n : ℕ}
    (o : S) {b J : ℝ} (hb : 0 < spinNoise b) (hJ : 0 < J) (q : Config S n) :
    1 ≤ (spinSize o b J q).toReal ∧ ∀ y : S,
      ‖(q y : Amb n) - q o‖ ≤ ((spinSize o b J q).toReal - 1) *
        (J * spinNoise b * euclNorm (y.1 - o.1) ^ 2) := by
  let M := ⨆ y : {y : S // y ≠ o}, ENNReal.ofReal (‖(q y.1 : Amb n) - q o‖ /
      (J * spinNoise b * euclNorm (y.1.1 - o.1) ^ 2))
  have he : (spinSize o b J q).toReal = 1 + M.toReal := by
    unfold spinSize
    rw [ENNReal.toReal_add ENNReal.one_ne_top (spinSize_sup_finite o b J q), ENNReal.toReal_one]
  have hM : 1 ≤ (spinSize o b J q).toReal := by
    rw [he]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine ⟨hM, fun y => ?_⟩
  by_cases hy : y = o
  · subst y
    simp [euclNorm]
  have hd := SpinCutoffBounds.one_le_distance (fun h => hy (Subtype.ext h))
  have hden : 0 < J * spinNoise b * euclNorm (y.1 - o.1) ^ 2 :=
    mul_pos (mul_pos hJ hb) (pow_pos (zero_lt_one.trans_le hd) _)
  have h := ENNReal.toReal_mono (spinSize_sup_finite o b J q)
    (le_iSup (fun y : {y : S // y ≠ o} => ENNReal.ofReal
      (‖(q y.1 : Amb n) - q o‖ / (J * spinNoise b * euclNorm (y.1.1 - o.1) ^ 2))) ⟨y, hy⟩)
  rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hden.le)] at h
  rw [he, add_sub_cancel_left]
  exact (div_le_iff₀ hden).mp h

/-- The chart velocity at fixed pole is bounded by the output velocity divided by noise. -/
theorem output_projection_velocity {S : Finset Lattice} {n : ℕ} (o : S) (b : ℝ)
    {g : ℝ} (hg : 0 < g) (q : Config S n) (u : S → Amb n) (hu : SpinVelocity o b q u)
    (y : S) :
    ‖g⁻¹ • spinProj (q o : Amb n) (u y)‖ ≤
      (spinNoise b / g) * euclNorm (y.1 - o.1) ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
  calc
    _ ≤ g⁻¹ * (spinNoise b * euclNorm (y.1 - o.1) ^ 2) :=
      mul_le_mul_of_nonneg_left ((spinProj_norm_le _ _).trans (hu y).2) (inv_nonneg.mpr hg.le)
    _ = _ := by ring

end SigmaModel.SpinContraction
