module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuity of Gaussian weights in the test profile

The second moment in Step 3 of the proof of Lemma 8.2 controls convergence of the
averaged weight when the profiles converge in the white-noise Hilbert space.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KPZ.TailsHeight

/-- The exponential weight of a fixed test with a fixed correction in its logarithm. -/
@[expose] public noncomputable def testWeight {l : ℝ≥0∞}
    {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) (c : ℝ) (h : NoiseSpace l) (ω : Ω) : ℝ :=
  Real.exp (ξ h ω - c)

section
variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)

include hξ

private theorem testWeight_integrable (c : ℝ) (h : NoiseSpace l) :
    Integrable (testWeight ξ c h) P := by
  unfold testWeight
  simp only [sub_eq_add_neg, Real.exp_add]
  exact (hξ.integrable_exp_eval h).mul_const _

/-- The annealed weight is the Gaussian Laplace transform. -/
public theorem integral_testWeight (c : ℝ) (h : NoiseSpace l) :
    ∫ ω, testWeight ξ c h ω ∂P = Real.exp (‖h‖ ^ 2 / 2 - c) := by
  simp only [testWeight, Real.exp_sub, div_eq_mul_inv]
  rw [integral_mul_const, hξ.integral_exp_eval, div_eq_mul_inv]

private theorem testWeight_memLp (c : ℝ) (h : NoiseSpace l) :
    MemLp (testWeight ξ c h) 2 P := by
  refine (memLp_two_iff_integrable_sq (testWeight_integrable hξ c h).aestronglyMeasurable).mpr ?_
  apply (testWeight_integrable hξ (2 * c) ((2 : ℝ) • h)).congr
  have hlin := hξ.ae_eval_smul_add 1 h h
  have hz : (1 : ℝ) • h + h = (2 : ℝ) • h := by rw [one_smul, two_smul]
  rw [hz] at hlin
  filter_upwards [hlin] with ω hω
  change Real.exp (ξ ((2 : ℝ) • h) ω - 2 * c) = (Real.exp (ξ h ω - c)) ^ 2
  rw [hω, pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem integral_testWeight_mul (c : ℝ) (h k : NoiseSpace l) :
    ∫ ω, testWeight ξ c h ω * testWeight ξ c k ω ∂P =
      Real.exp (‖h + k‖ ^ 2 / 2 - 2 * c) := by
  rw [← integral_testWeight hξ]
  apply integral_congr_ae
  have hh := hξ.ae_eval_smul_add 1 h k
  rw [one_smul] at hh
  filter_upwards [hh] with ω hω
  simp only [testWeight, ← Real.exp_add, hω, one_mul]
  congr 1
  ring

private theorem integral_sq_weight_sub (c : ℝ) (h k : NoiseSpace l) :
    ∫ ω, (testWeight ξ c h ω - testWeight ξ c k ω) ^ 2 ∂P =
      Real.exp (‖h + h‖ ^ 2 / 2 - 2 * c) + Real.exp (‖k + k‖ ^ 2 / 2 - 2 * c) -
        2 * Real.exp (‖h + k‖ ^ 2 / 2 - 2 * c) := by
  have hi (a b : NoiseSpace l) : Integrable (fun ω => testWeight ξ c a ω * testWeight ξ c b ω) P :=
    (testWeight_memLp hξ c a).integrable_mul (testWeight_memLp hξ c b)
  have he (ω : Ω) : (testWeight ξ c h ω - testWeight ξ c k ω) ^ 2 =
      testWeight ξ c h ω * testWeight ξ c h ω + testWeight ξ c k ω * testWeight ξ c k ω -
        2 * (testWeight ξ c h ω * testWeight ξ c k ω) := by ring
  simp_rw [he]
  have hh : Integrable (fun ω => testWeight ξ c h ω * testWeight ξ c h ω +
      testWeight ξ c k ω * testWeight ξ c k ω) P := (hi h h).add (hi k k)
  rw [integral_sub hh ((hi h k).const_mul 2),
    integral_add (hi h h) (hi k k), integral_const_mul,
    integral_testWeight_mul hξ, integral_testWeight_mul hξ, integral_testWeight_mul hξ]

/-- Hilbert-norm convergence of tests implies (L^1) convergence of their weights. -/
public theorem tendsto_integral_abs_weight_sub [IsProbabilityMeasure P] (c : ℝ)
    {h : ℕ → NoiseSpace l} {k : NoiseSpace l} (hk : Tendsto h atTop (𝓝 k)) :
    Tendsto (fun n => ∫ ω, |testWeight ξ c (h n) ω - testWeight ξ c k ω| ∂P) atTop (𝓝 0) := by
  let D := fun n ω => |testWeight ξ c (h n) ω - testWeight ξ c k ω|
  let J := fun n => ∫ ω, (testWeight ξ c (h n) ω - testWeight ξ c k ω) ^ 2 ∂P
  have hD (n : ℕ) : MemLp (D n) 2 P :=
    ((testWeight_memLp hξ c (h n)).sub (testWeight_memLp hξ c k)).norm
  have hle (n : ℕ) : (∫ ω, D n ω ∂P) ≤ Real.sqrt (J n) := by
    have hvar := variance_nonneg (μ := P) (X := D n)
    rw [variance_eq_sub (hD n)] at hvar
    have hsq : ∫ ω, D n ω ^ 2 ∂P = J n := integral_congr_ae
      (ae_of_all _ fun ω => sq_abs _)
    change 0 ≤ (∫ ω, D n ω ^ 2 ∂P) - (∫ ω, D n ω ∂P) ^ 2 at hvar
    rw [hsq] at hvar
    exact (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)).mpr (by linarith only [hvar])
  have hj : Tendsto J atTop (𝓝 0) := by
    have h₁ := Real.continuous_exp.continuousAt.tendsto.comp
      (((hk.add hk).norm.pow 2).div_const 2 |>.sub_const (2 * c))
    have h₂ := Real.continuous_exp.continuousAt.tendsto.comp
      (((hk.add (tendsto_const_nhds (x := k))).norm.pow 2).div_const 2 |>.sub_const (2 * c))
    have hz (x : ℝ) : x + x - 2 * x = 0 := by ring
    simp_rw [J, integral_sq_weight_sub hξ]
    have hh := (h₁.add (tendsto_const_nhds (x := Real.exp (‖k + k‖ ^ 2 / 2 - 2 * c)))).sub
      (h₂.const_mul 2)
    change Tendsto _ _ (𝓝 (_ + _ - 2 * _)) at hh
    rw [hz] at hh
    exact hh

  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Real.sqrt_zero] using hj.sqrt) (fun _ => integral_nonneg fun _ => abs_nonneg _) hle

end

end KPZ.TailsHeight
