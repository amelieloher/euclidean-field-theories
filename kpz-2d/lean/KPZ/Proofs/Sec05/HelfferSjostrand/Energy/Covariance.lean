module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Height

/-!
# Covariance of a linear functional of the noise

Let `Z` be a square-integrable random element of `C(𝕋_l)` with `E[Z(x) Z(y)] = w^l(x - y)`.
Then `E[L(Z)²] = |L|²_w`, the energy of (2.5), for every continuous linear functional `L`. If
`Z` is centered, so is `L(Z)`.
-/

open Filter MeasureTheory
open scoped ENNReal KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {A : Type*} [MeasurableSpace A] {μ : Measure A}
variable {Z : A → PeriodicHeight l}

private theorem integrable_smul_height (hZ : MemLp Z 2 μ) (L : PeriodicHeight l →L[ℝ] ℝ) :
    Integrable (fun ω => L (Z ω) • Z ω) μ := by
  refine (((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ).const_mul ‖L‖).mono'
    ((L.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable).smul
      hZ.aestronglyMeasurable) ?_
  exact ae_of_all _ fun ω => by
    rw [norm_smul, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)

/-- A centered periodic noise stays centered after applying any continuous linear functional. -/
public theorem integral_apply_height_eq_zero [IsFiniteMeasure μ] (hZ : MemLp Z 2 μ)
    (hmean : ∀ x, ∫ ω, (Z ω).1 x ∂μ = 0) (L : PeriodicHeight l →L[ℝ] ℝ) :
    ∫ ω, L (Z ω) ∂μ = 0 := by
  have hi := hZ.integrable one_le_two
  rw [L.integral_comp_comm hi]
  have hzero : (∫ ω, Z ω ∂μ) = 0 := by
    apply PeriodicHeight.ext
    intro x
    change PeriodicHeight.evalCLM x (∫ ω, Z ω ∂μ) = 0
    rw [← (PeriodicHeight.evalCLM x).integral_comp_comm hi]
    exact hmean x
  rw [hzero, map_zero]

private theorem integral_mul_eval (hZ : MemLp Z 2 μ) (L : PeriodicHeight l →L[ℝ] ℝ)
    (x : Plane) :
    (∫ ω, L (Z ω) • Z ω ∂μ).1 x = ∫ ω, L (Z ω) * (Z ω).1 x ∂μ := by
  change PeriodicHeight.evalCLM x (∫ ω, L (Z ω) • Z ω ∂μ) = _
  rw [← (PeriodicHeight.evalCLM x).integral_comp_comm (integrable_smul_height hZ L)]
  simp only [map_smul, smul_eq_mul, PeriodicHeight.evalCLM_apply]

/-- The diagonal of the covariance bilinear form is the dual energy of (2.5). -/
public theorem integral_apply_height_sq (hZ : MemLp Z 2 μ) (η : Mollifier) (d v : ℝ)
    (hCov : ∀ x y, (∫ ω, (Z ω).1 x * (Z ω).1 y ∂μ) = torusPotential η d v l (x - y))
    (L : PeriodicHeight l →L[ℝ] ℝ) :
    ∫ ω, (L (Z ω)) ^ 2 ∂μ = dualEnergy η d v l L := by
  let row (x : Plane) : PeriodicHeight l := ∫ ω, (Z ω).1 x • Z ω ∂μ
  have hrow (x : Plane) : row x = toPeriodic l (fun y => torusPotential η d v l (x - y)) := by
    have e : ⇑(row x).1 = fun y => torusPotential η d v l (x - y) := by
      funext y
      exact (integral_mul_eval hZ (PeriodicHeight.evalCLM x) y).trans (hCov x y)
    rw [← e, PeriodicHeight.toPeriodic_coe]
  let g : PeriodicHeight l := ∫ ω, L (Z ω) • Z ω ∂μ
  have hg (x : Plane) : g.1 x = L (row x) := by
    rw [integral_mul_eval hZ L x]
    change _ = L (∫ ω, PeriodicHeight.evalCLM x (Z ω) • Z ω ∂μ)
    rw [← L.integral_comp_comm (integrable_smul_height hZ (PeriodicHeight.evalCLM x))]
    simp only [map_smul, smul_eq_mul, PeriodicHeight.evalCLM_apply]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have he : ⇑g.1 = fun x => L (toPeriodic l (fun y => torusPotential η d v l (x - y))) := by
    funext x
    rw [hg, hrow]
  rw [dualEnergy, ← he, PeriodicHeight.toPeriodic_coe]
  simp_rw [pow_two]
  show (∫ ω, L (Z ω) * L (Z ω) ∂μ) = L (∫ ω, L (Z ω) • Z ω ∂μ)
  rw [← L.integral_comp_comm (integrable_smul_height hZ L)]
  simp only [map_smul, smul_eq_mul]

end KPZ.HelfferSjostrand.Energy
