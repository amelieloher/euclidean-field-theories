module

public import SigmaModel.Statements.Bg.Sphere.Packing
public import SigmaModel.Proofs.Bg.Sphere.Polar.Caps

/-!
# SpherePacking

At L2842–L2846, the chord balls around a finite set of centers cover less than
the entire sphere when the number of balls times their squared radius is small.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel.Bg

theorem SpherePacking.proof : SpherePacking.Stmt := by
  intro n hn
  have hn₀ : 0 < n := by omega
  have := isProbabilityMeasure_sphUnif hn₀
  obtain ⟨_, A, _, hA, _, hcap⟩ := SpherePolar.cap_bounds n hn₀
  let K := A * 2 ^ (n - 1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  intro m r hr hr₁ hsmall centers
  let U := ⋃ i, ball (centers i) (2 * r)
  have hpow : r ^ (n - 1) ≤ r ^ 2 :=
    pow_le_pow_of_le_one hr.le hr₁ (by omega)
  have hball (i : Fin m) :
      sphUnif n (ball (centers i) (2 * r)) ≤ ENNReal.ofReal (K * r ^ 2) := by
    refine (hcap _ _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hK.le
  have hmeasure : sphUnif n U ≤ ENNReal.ofReal ((m : ℝ) * (K * r ^ 2)) := calc
    sphUnif n U ≤ ∑' i : Fin m, sphUnif n (ball (centers i) (2 * r)) :=
      measure_iUnion_le _
    _ ≤ ∑' _ : Fin m, ENNReal.ofReal (K * r ^ 2) := ENNReal.tsum_le_tsum hball
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  have htotal : (m : ℝ) * (K * r ^ 2) < 1 := by
    have h := mul_lt_mul_of_pos_left hsmall hK
    rw [mul_inv_cancel₀ hK.ne'] at h
    simpa only [mul_left_comm] using h
  have hproper : U ≠ univ := by
    intro h
    rw [h, measure_univ] at hmeasure
    have hle : ENNReal.ofReal 1 ≤ ENNReal.ofReal ((m : ℝ) * (K * r ^ 2)) := by
      simpa only [ENNReal.ofReal_one] using hmeasure
    exact (not_le_of_gt htotal) ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle)
  obtain ⟨p, hp⟩ := Set.nonempty_compl.2 hproper
  refine ⟨p, fun i => ?_⟩
  have hi : p ∉ ball (centers i) (2 * r) :=
    fun h => hp (Set.mem_iUnion.2 ⟨i, h⟩)
  have hd : 2 * r ≤ dist p (centers i) := not_lt.mp (mt mem_ball.mpr hi)
  linarith

end SigmaModel.Bg
