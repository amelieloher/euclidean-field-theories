module

public import SigmaModel.Statements.Prob.Variance
public import SigmaModel.Proofs.Prob.Schur.WeightedSquare
public import SigmaModel.Proofs.Prob.Schur.CauchySchwarz

/-!
# ProbCovarianceSchur, P2:L6117–6125
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

private theorem covarianceSchur :
    ProbCovarianceSchur.Stmt := by
  intro A B _ _ μ _ ν _ p ε hp hp₀ hε hrow hcol u v hu hv hu₂ hv₂
  let w : A × B → ℝ := fun z => |p z - 1|
  have hw : Measurable w := continuous_abs.measurable.comp (hp.sub measurable_const)
  have hw₀ (z : A × B) : 0 ≤ w z := abs_nonneg _
  obtain ⟨hi, hb⟩ := ProbSchur.weighted_square_fst hw hw₀ hu hu₂ hrow
  have hws : Measurable (fun z : B × A => w z.swap) := hw.comp measurable_swap
  obtain ⟨hj', hc'⟩ := ProbSchur.weighted_square_fst hws
    (fun z => hw₀ z.swap) hv hv₂ hcol
  have hj : Integrable (fun z : A × B => v z.2 ^ 2 * w z) (μ.prod ν) := hj'.swap
  have hc : (∫ z : A × B, v z.2 ^ 2 * w z ∂μ.prod ν) ≤
      ε * ∫ b, v b ^ 2 ∂ν := by
    rw [← integral_prod_swap (fun z : A × B => v z.2 ^ 2 * w z)]
    exact hc'
  let f : A × B → ℝ := fun z => |u z.1| * Real.sqrt (w z)
  let g : A × B → ℝ := fun z => |v z.2| * Real.sqrt (w z)
  have hf : Measurable f :=
    (continuous_abs.measurable.comp (hu.comp measurable_fst)).mul
      (Real.continuous_sqrt.measurable.comp hw)
  have hg : Measurable g :=
    (continuous_abs.measurable.comp (hv.comp measurable_snd)).mul
      (Real.continuous_sqrt.measurable.comp hw)
  have hfs (z : A × B) : f z ^ 2 = u z.1 ^ 2 * w z := by
    simp [f, mul_pow, sq_abs, Real.sq_sqrt (hw₀ z)]
  have hgs (z : A × B) : g z ^ 2 = v z.2 ^ 2 * w z := by
    simp [g, mul_pow, sq_abs, Real.sq_sqrt (hw₀ z)]
  have hf₂ : MemLp f 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (by simpa only [hfs] using hi)
  have hg₂ : MemLp g 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 (by simpa only [hgs] using hj)
  have hf₀ (z : A × B) : 0 ≤ f z := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hg₀ (z : A × B) : 0 ≤ g z := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have habs (z : A × B) : |u z.1 * v z.2 * (p z - 1)| = f z * g z := by
    simp only [abs_mul, f, g, w]
    rw [show |u z.1| * Real.sqrt |p z - 1| * (|v z.2| * Real.sqrt |p z - 1|) =
      |u z.1| * |v z.2| * (Real.sqrt |p z - 1| ^ 2) by ring,
      Real.sq_sqrt (abs_nonneg _)]
  constructor
  · apply (hf₂.integrable_mul hg₂).mono
      (((hu.comp measurable_fst).mul (hv.comp measurable_snd)).mul
        (hp.sub measurable_const)).aestronglyMeasurable
    exact .of_forall fun z => by
      change ‖u z.1 * v z.2 * (p z - 1)‖ ≤ ‖f z * g z‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, habs,
        abs_of_nonneg (mul_nonneg (hf₀ z) (hg₀ z))]
  · have hcs := ProbSchur.abs_integral_mul_le_sqrt hf₂ hg₂
    rw [abs_of_nonneg (integral_nonneg fun z => mul_nonneg (hf₀ z) (hg₀ z))] at hcs
    simp_rw [hfs, hgs] at hcs
    calc
      _ ≤ ∫ z : A × B, |u z.1 * v z.2 * (p z - 1)| ∂μ.prod ν :=
        abs_integral_le_integral_abs
      _ = ∫ z, f z * g z ∂μ.prod ν := by simp_rw [habs]
      _ ≤ _ := hcs
      _ ≤ Real.sqrt (ε * ∫ a, u a ^ 2 ∂μ) *
          Real.sqrt (ε * ∫ b, v b ^ 2 ∂ν) :=
        mul_le_mul (Real.sqrt_le_sqrt hb) (Real.sqrt_le_sqrt hc)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul hε, Real.sqrt_mul hε]
        calc
          _ = Real.sqrt ε ^ 2 * Real.sqrt (∫ a, u a ^ 2 ∂μ) *
              Real.sqrt (∫ b, v b ^ 2 ∂ν) := by ring
          _ = _ := by rw [Real.sq_sqrt hε]

theorem ProbCovarianceSchur.proof : ProbCovarianceSchur.Stmt := covarianceSchur

end SigmaModel
