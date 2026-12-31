module

public import SigmaModel.Proofs.Euclid.Weighted.Radial
public import SigmaModel.Proofs.Euclid.Weighted.Blocks
public import SigmaModel.Proofs.Euclid.Weighted.Truncation

/-! Scalar norm inequality for the conjugated form, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Finset Filter
open scoped ENNReal NNReal
noncomputable section

variable {J : Type*} [Fintype J]

@[expose] def hilbertNorm (v : J → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ J)‖

theorem hilbertNorm_sq (v : J → ℝ) : hilbertNorm v ^ 2 = sqNorm v := by
  unfold hilbertNorm sqNorm
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem hilbertNorm_eq (v : J → ℝ) : hilbertNorm v = Real.sqrt (sqNorm v) := by
  simp only [hilbertNorm, EuclideanSpace.norm_eq, sqNorm, Real.norm_eq_abs, sq_abs]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U F Q : Ω → J → ℝ}

theorem scalar_test (m : ℝ) (hm : 0 < m)
    (hU : ∀ A, MemLp (fun z => U z A) 2 μ)
    (hF : ∀ A, MemLp (fun z => F z A) 2 μ)
    (hQ : ∀ A, MemLp (fun z => Q z A) 2 μ)
    (hcoer : ∀ z, m * sqNorm (U z) - (∑ A, F z A * U z A) ≤ ∑ A, Q z A * U z A)
    (q R δ : ℝ) (hq : 0 ≤ q) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hE : (∫ z, ∑ A, Q z A * radial (truncatedPower q R δ) (U z) A ∂μ) ≤ 0) :
    (∫ z, truncatedPower q R δ (hilbertNorm (U z)^2) *
      (hilbertNorm (U z)^2 - (m⁻¹*hilbertNorm (F z))*hilbertNorm (U z)) ∂μ) ≤ 0 := by
  let u := fun z => hilbertNorm (U z)
  let f := fun z => hilbertNorm (F z)
  let h := fun z => truncatedPower q R δ (u z^2)
  have hu : MemLp u 2 μ := (memLp_toLp.mpr hU).norm
  have hf : MemLp f 2 μ := (memLp_toLp.mpr hF).norm
  have hB (z : Ω) := truncated_bounds hq hR hδ hδR (u z^2) (sq_nonneg _)
  have hmeas : AEStronglyMeasurable h μ := by
    have hu2 := hu.aestronglyMeasurable.aemeasurable.pow_const (2:ℕ)
    exact ((Real.continuous_rpow_const hq).measurable.comp_aemeasurable
      ((hu2.add_const δ).div ((hu2.div_const R).const_add 1))).aestronglyMeasurable
  have hbd : ∀ᵐ z ∂μ, ‖h z‖ ≤ R^q :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hB z).1]; exact (hB z).2
  have hu2 : Integrable (fun z => u z^2) μ := by
    simp only [pow_two]
    exact hu.integrable_mul hu
  have hfu : Integrable (fun z => (m⁻¹*f z)*u z) μ := (hf.const_mul m⁻¹).integrable_mul hu
  have hL : Integrable (fun z => h z*(u z^2-(m⁻¹*f z)*u z)) μ :=
    (hu2.sub hfu).bdd_mul hmeas hbd
  have hR' : Integrable (fun z => ∑ A, Q z A * radial (truncatedPower q R δ) (U z) A) μ := by
    apply integrable_finsetSum
    intro A _
    apply Integrable.congr (((hQ A).integrable_mul (hU A)).bdd_mul hmeas hbd)
    filter_upwards with z
    dsimp [radial, h, u]
    rw [hilbertNorm_sq]
    ring
  have hpoint (z : Ω) : m*(h z*(u z^2-(m⁻¹*f z)*u z)) ≤
      ∑ A, Q z A * radial (truncatedPower q R δ) (U z) A := by
    have hc := hcoer z
    have hb := Real.sum_mul_le_sqrt_mul_sqrt univ (F z) (U z)
    change (∑ A, F z A * U z A) ≤ Real.sqrt (sqNorm (F z)) * Real.sqrt (sqNorm (U z)) at hb
    rw [← hilbertNorm_eq, ← hilbertNorm_eq] at hb
    change (∑ A, F z A * U z A) ≤ f z * u z at hb
    rw [← hilbertNorm_sq] at hc
    change m*u z^2 - _ ≤ _ at hc
    have he : (∑ A, Q z A * radial (truncatedPower q R δ) (U z) A) =
        h z * ∑ A, Q z A * U z A := by
      unfold radial h u
      rw [hilbertNorm_sq, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    calc
      _ = h z*(m*u z^2-f z*u z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hc, hb]) (hB z).1
  have hI := integral_mono (hL.const_mul m) hR' hpoint
  rw [integral_const_mul] at hI
  exact nonpos_of_mul_nonpos_right (hI.trans hE) hm

end
end SigmaModel.EuclidWeighted
