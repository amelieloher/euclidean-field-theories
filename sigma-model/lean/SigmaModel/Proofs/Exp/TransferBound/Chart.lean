module

public import SigmaModel.Defs.Exp.Step
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Bg.Gauss.Sphere.GraphArea

/-!
# Graph chart geometry for DensityTransferBound (L1507–L1512)

Within the positive hemisphere, tangent projection inverts the graph chart. The clipped
readout remains equivariant everywhere, including the branch used outside the tangent ball.
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory

variable {n : ℕ}

/-- The chord cutoff keeps a fixed physical spin in the positive hemisphere. -/
theorem inner_eq_one_sub_chord (t q : Sph n) :
    inner ℝ (t : Amb n) (q : Amb n) = 1 - ‖(q : Amb n) - (t : Amb n)‖ ^ 2 / 2 := by
  have ht : ‖(t : Amb n)‖ = 1 := norm_eq_of_mem_sphere t
  have hq : ‖(q : Amb n)‖ = 1 := norm_eq_of_mem_sphere q
  rw [norm_sub_sq_real, ht, hq, real_inner_comm (q : Amb n) (t : Amb n)]
  ring

/-- Recover a spin from its projected coordinate in the positive hemisphere. -/
theorem chartSpin_tang (t q : Sph n) (h : 0 ≤ inner ℝ (t : Amb n) (q : Amb n)) :
    chartSpin t (q : Amb n) = q := by
  let u : ℝ := inner ℝ (t : Amb n) (q : Amb n)
  have ht : ‖(t : Amb n)‖ = 1 := norm_eq_of_mem_sphere t
  have hq : ‖(q : Amb n)‖ = 1 := norm_eq_of_mem_sphere q
  have hnorm : ‖tang (t : Amb n) (q : Amb n)‖ ^ 2 = 1 - u ^ 2 := by
    unfold tang
    rw [norm_sub_sq_real, hq, norm_smul, ht, mul_one,
      real_inner_smul_right, real_inner_comm (q : Amb n) (t : Amb n)]
    have hu : inner ℝ (q : Amb n) (t : Amb n) = u := real_inner_comm _ _
    rw [hu]
    change 1 ^ 2 - 2 * (u * u) + ‖u‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hball : ‖tang (t : Amb n) (q : Amb n)‖ ≤ 1 := by
    nlinarith only [hnorm, sq_nonneg u, norm_nonneg (tang (t : Amb n) (q : Amb n))]
  apply Subtype.ext
  rw [chartSpin, dite_eq_left hball]
  change √(1 - ‖tang (t : Amb n) (q : Amb n)‖ ^ 2) • (t : Amb n) + tang (t : Amb n) q = q
  rw [hnorm, show (1 : ℝ) - (1 - u ^ 2) = u ^ 2 by ring, Real.sqrt_sq h]
  rw [tang, add_comm, sub_add_cancel]

/-- Rotate the tangent coordinate and the pole of the readout together. -/
theorem chartSpin_isometry (R : Amb n ≃ₗᵢ[ℝ] Amb n) (t t' : Sph n)
    (ht : (t' : Amb n) = R (t : Amb n)) (v : Amb n) :
    (chartSpin t' (R v) : Amb n) = R (chartSpin t v : Amb n) := by
  have h : tang (t' : Amb n) (R v) = R (tang (t : Amb n) v) := by
    rw [tang, tang, ht, R.inner_map_map, map_sub, map_smul]
  have hb : ‖tang (t' : Amb n) (R v)‖ = ‖tang (t : Amb n) v‖ := by rw [h, R.norm_map]
  by_cases hv : ‖tang (t : Amb n) v‖ ≤ 1
  · have hv' : ‖tang (t' : Amb n) (R v)‖ ≤ 1 := hb.trans_le hv
    rw [chartSpin, chartSpin, dite_eq_left hv, dite_eq_left hv']
    change √(1 - ‖tang (t' : Amb n) (R v)‖ ^ 2) • (t' : Amb n) + tang (t' : Amb n) (R v) =
      R (√(1 - ‖tang (t : Amb n) v‖ ^ 2) • (t : Amb n) + tang (t : Amb n) v)
    rw [hb, h, ht, map_add, map_smul]
  · have hv' : ¬ ‖tang (t' : Amb n) (R v)‖ ≤ 1 := by simpa only [hb] using hv
    rw [chartSpin, chartSpin, dite_eq_right hv, dite_eq_right hv']
    change -(t' : Amb n) = R (-(t : Amb n))
    rw [ht, map_neg]

/-- The graph-chart readout, including its antipodal branch, is measurable. -/
theorem chartSpin_measurable (t : Sph n) : Measurable (chartSpin t) := by
  have he : (fun v : Amb n => (chartSpin t v : Amb n)) = fun v =>
      if ‖tang (t : Amb n) v‖ ≤ 1 then
        √(1 - ‖tang (t : Amb n) v‖ ^ 2) • (t : Amb n) + tang (t : Amb n) v
      else -(t : Amb n) := by
    funext v
    by_cases h : ‖tang (t : Amb n) v‖ ≤ 1
    · simp only [chartSpin, dite_eq_left h, ite_eq_left h]
    · simp only [chartSpin, dite_eq_right h, ite_eq_right h]
      rfl
  have h : Measurable (fun v : Amb n => (chartSpin t v : Amb n)) := by
    rw [he]
    have ht : Continuous (fun v : Amb n => tang (t : Amb n) v) := (tangL (t : Amb n)).continuous
    have hm : MeasurableSet {v : Amb n | ‖tang (t : Amb n) v‖ ≤ 1} :=
      (isClosed_le ht.norm continuous_const).measurableSet
    have hp : Measurable (fun v : Amb n =>
        √(1 - ‖tang (t : Amb n) v‖ ^ 2) • (t : Amb n) + tang (t : Amb n) v) :=
      (((continuous_const.sub (ht.norm.pow 2)).sqrt.smul continuous_const).add ht).measurable
    exact hp.ite hm measurable_const
  exact h.subtype_mk

end SigmaModel.DensityTransferBound
