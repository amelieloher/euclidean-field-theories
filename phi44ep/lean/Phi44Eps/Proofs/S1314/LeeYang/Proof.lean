module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S1314.LeeYang.Finite
import Phi44Eps.Proofs.S1314.LeeYang.Product
import Phi44Eps.Proofs.S1314.UniformField.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.LeeYang.Proof
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# The mean of the sum of the spins in a uniform field

Target `uniformFieldLeeYang : Phi44Eps.UniformFieldLeeYang.Stmt`; paper `paper/phi44eps.tex`, e.magn.LY, line 4641.

The sum `X` of the spins of a finite ferromagnet at zero field is a variable as in Lemma 5.3 with `f = 1`. So `E[e^{hX}] = e^{vh²/2} ∏ (1 + u_j h²)` for real `h`. The derivative of the
logarithm is the mean of `X` in the field `h`. The derivative of the mean is the sum of the covariances, which is the variance of `X`; it is at most the quotient of the mean by `h`,
because this quotient does not increase.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace UniformLeeYang

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

private theorem continuous_total : Continuous fun φ : X → ℝ => ∑ x, φ x := by fun_prop

/-- The law of the sum of the spins is one of those in Lemma 5.3. -/
private theorem isLeeYangLaw_total (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) : IsLeeYangLaw ((ferroLaw g b J 0).map fun φ => ∑ x, φ x) := by
  have hP := isProbabilityMeasure_ferroLaw hgb.1 b J 0
  refine ⟨(Measure.isProbabilityMeasure_map_iff continuous_total.aemeasurable).2 hP, fun _ => (ferroLaw g b J 0).map fun φ => ∑ x, φ x, _,
    fun _ => ⟨X, inferInstance, g, b, J, fun _ => 1, hgb, hJ, fun _ => zero_le_one, ?_⟩, fun _ => le_rfl, fun F _ _ => tendsto_const_nhds⟩
  simp only [one_mul]

private theorem jointCumulant_total (μ : Measure (X → ℝ)) (n : ℕ) :
    jointCumulant (μ.map fun φ => ∑ x, φ x) (fun (_ : Fin n) s => s) = jointCumulant μ fun (_ : Fin n) φ => ∑ x, φ x := by
  unfold jointCumulant
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => ?_)
  exact integral_map continuous_total.aemeasurable (by fun_prop : Continuous fun s : ℝ => ∏ _i ∈ Q, s).aestronglyMeasurable

private theorem secondMoment_total (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) :
    ∫ s, s ^ 2 ∂(ferroLaw g b J 0).map (fun φ => ∑ x, φ x) = ∑ x, ∑ y, pairMoment (ferroLaw g b J 0) x y := by
  have hi (x y : X) : Integrable (fun φ : X → ℝ => φ x * φ y) (ferroLaw g b J 0) :=
    integrable_ferroLaw hg b J 0 (by fun_prop) (expBounded_mul (FieldCovariance.expBounded_apply x) (FieldCovariance.expBounded_apply y))
  rw [integral_map continuous_total.aemeasurable (by fun_prop : Continuous fun s : ℝ => s ^ 2).aestronglyMeasurable]
  simp only [sq, sum_mul_sum, pairMoment]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  exact sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => hi x y

/-- The product formula at a real number. -/
private theorem real_transform {ν : Measure ℝ} {v : ℝ} {u : ℕ → ℝ}
    (hz : ∀ z : ℂ, Multipliable (fun j => 1 + (u j : ℂ) * z ^ 2) ∧ ∫ s, Complex.exp (z * s) ∂ν = Complex.exp (v * z ^ 2 / 2) * ∏' j, (1 + (u j : ℂ) * z ^ 2))
    (hu : Summable u) (h : ℝ) : ∫ s, Real.exp (h * s) ∂ν = Real.exp (v * h ^ 2 / 2) * ∏' j, (1 + u j * h ^ 2) := by
  have h1 := (hz h).2
  have hm : Multipliable fun j => 1 + u j * h ^ 2 := Real.multipliable_one_add_of_summable (hu.mul_right _)
  have h2 : ((∏' j, (1 + u j * h ^ 2) : ℝ) : ℂ) = ∏' j, (1 + (u j : ℂ) * (h : ℂ) ^ 2) := by
    refine (hm.map_tprod Complex.ofRealHom Complex.continuous_ofReal).trans (tprod_congr fun j => ?_)
    simp
  have h3 : ((∫ s, Real.exp (h * s) ∂ν : ℝ) : ℂ) = ∫ s : ℝ, Complex.exp (h * s) ∂ν := by
    rw [← integral_complex_ofReal]
    simp
  refine Complex.ofReal_injective ?_
  rw [h3, h1, Complex.ofReal_mul, h2]
  simp

/-- The derivative of the sum of the means is the sum of the covariances. -/
private theorem hasDerivAt_total (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : ℝ) :
    HasDerivAt (fun h : ℝ => ∑ x, fieldMean (ferroLaw g b J fun _ => h) x) (∑ x, ∑ y, fieldCov (ferroLaw g b J fun _ => h) x y) h :=
  HasDerivAt.fun_sum fun x _ => UniformField.hasDerivAt_finiteMean hgb hJ.1 x h

/-- The sum of the covariances is a variance. -/
private theorem covariance_total_nonneg (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : ℝ) : 0 ≤ ∑ x, ∑ y, fieldCov (ferroLaw g b J fun _ => h) x y := by
  have hP := isProbabilityMeasure_ferroLaw hg b J fun _ => h
  have h1 := FieldCovariance.covariance_linearSum (μ := ferroLaw g b J fun _ => h) (FieldCovariance.memLp_apply hg b J _) univ univ (fun _ => 1) fun _ => 1
  simp only [one_mul, mul_one] at h1
  have hm : Measurable (linearSum univ fun _ : X => (1 : ℝ)) := Finset.measurable_fun_sum _ fun x _ => (measurable_pi_apply x).const_mul _
  rw [← h1, covariance_self hm.aemeasurable]
  exact variance_nonneg _ _

/-- The derivative of the sum of the means is at most the quotient by the field. -/
private theorem covariance_total_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {h : ℝ} (hh : 0 < h) :
    ∑ x, ∑ y, fieldCov (ferroLaw g b J fun _ => h) x y ≤ (∑ x, fieldMean (ferroLaw g b J fun _ => h) x) / h := by
  have hd := (hasDerivAt_total hgb hJ h).tendsto_slope.mono_left (nhdsWithin_mono h (fun s (hs : h < s) => hs.ne') : 𝓝[>] h ≤ 𝓝[≠] h)
  refine le_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : h < s := hs
  have h1 : (∑ x, fieldMean (ferroLaw g b J fun _ => s) x) / s ≤ (∑ x, fieldMean (ferroLaw g b J fun _ => h) x) / h := by
    rw [sum_div, sum_div]
    exact sum_le_sum fun x _ => UniformField.finiteMean_div_le hgb hJ x hh hs.le
  rw [div_le_iff₀ (hh.trans hs)] at h1
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hs), mul_sub, div_mul_cancel₀ _ hh.ne']
  exact sub_le_sub_right h1 _

end UniformLeeYang

open UniformLeeYang

/-- **The mean of the sum of the spins in a uniform field** (e.magn.LY, line 4641). -/
theorem uniformFieldLeeYang : Phi44Eps.UniformFieldLeeYang.Stmt := by
  intro X _ g b J hgb hJ
  have hg := hgb.1
  obtain ⟨-, v, u, hv, hu, hs, hvar, hz, hcum⟩ := leeYang _ (isLeeYangLaw_total hgb hJ)
  refine ⟨v, u, hv, hu, hs, hvar.trans (secondMoment_total hg b J), fun n hn => ?_, fun h =>
    ⟨?_, hasDerivAt_total hgb hJ h, covariance_total_nonneg hg b J h, covariance_total_le hgb hJ⟩⟩
  · rw [← (hcum n hn).1, jointCumulant_total]
  · have hZ (s : ℝ) : 0 < UniformField.partitionIntegral g b J fun _ => s := integral_exp_ferroExponent_pos hg b J _
    have hZ0 : 0 < UniformField.partitionIntegral g b J 0 := integral_exp_ferroExponent_pos hg b J _
    have e (s : ℝ) : Real.log (Real.exp (v * s ^ 2 / 2) * ∏' j, (1 + u j * s ^ 2)) =
        Real.log (UniformField.partitionIntegral g b J fun _ => s) - Real.log (UniformField.partitionIntegral g b J 0) := by
      rw [← real_transform hz hs s, integral_map continuous_total.aemeasurable (by fun_prop : Continuous fun r : ℝ => Real.exp (s * r)).aestronglyMeasurable,
        integral_exp_mul_sum hg, Real.log_div (hZ s).ne' hZ0.ne']
    have h1 := hasDerivAt_log_product v hu hs h
    simp only [e] at h1
    exact ((hasDerivAt_log_partitionIntegral hg b J h).sub_const _).unique h1

end Phi44Eps.Proofs
