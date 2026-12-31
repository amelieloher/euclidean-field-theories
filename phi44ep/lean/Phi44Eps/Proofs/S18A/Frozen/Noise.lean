module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Phi44Eps.Proofs.S9.ChainEquation.Wiener
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The noise of one step of the recursion with a frozen drift

Paper `paper/phi44eps.tex`, lines 7750–7754. The integral of `e^{-(σ-t)} √2 Bᵀ dw(t)` over `[0,σ]` is defined for every continuous path by an integration by parts (`frozenNoise`). For a
Brownian motion it is a centred Gaussian field with the covariance `(1 - e^{-2σ}) Bᵀ B`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.FrozenDrift

open Reversible Reversible.Wiener

variable {X : Type} [Fintype X]

/-- `∫₀^σ e^{-(σ-t)} √2 Bᵀ dw(t)` for a continuous path `w`, by integration by parts. -/
@[expose] noncomputable def frozenNoise (B : Matrix X X ℝ) (σ : ℝ) (w : WienerPath X) (x : X) : ℝ :=
  √2 * ∑ y, B y x * ((w σ.toNNReal y - w 0 y) - ∫ u in (0 : ℝ)..σ, Real.exp (-(σ - u)) * (w u.toNNReal y - w 0 y))

theorem continuous_coord (w : WienerPath X) (y : X) : Continuous fun u : ℝ => w u.toNNReal y - w 0 y :=
  (((PiLp.continuous_apply 2 (fun _ : X => ℝ) y).comp w.continuous).comp continuous_real_toNNReal).sub continuous_const

theorem measurable_frozenNoise (B : Matrix X X ℝ) (σ : ℝ) : Measurable (frozenNoise B σ) := by
  refine measurable_pi_iff.2 fun x => (Finset.measurable_fun_sum _ fun y _ => Measurable.const_mul ?_ _).const_mul _
  refine ((measurable_eval_coord _ y).sub (measurable_eval_coord _ y)).sub ?_
  have h : Measurable (Function.uncurry fun (u : ℝ) (w : WienerPath X) => Real.exp (-(σ - u)) * (w u.toNNReal y - w 0 y)) :=
    measurable_uncurry_of_continuous_of_measurable (fun w => (by fun_prop : Continuous fun u : ℝ => Real.exp (-(σ - u))).mul (continuous_coord w y))
      fun u => ((measurable_eval_coord _ y).sub (measurable_eval_coord _ y)).const_mul _
  have h1 (s : Set ℝ) : Measurable fun w : WienerPath X => ∫ u in s, Real.exp (-(σ - u)) * (w u.toNNReal y - w 0 y) :=
    (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict s)).measurable
  simp only [intervalIntegral]
  exact (h1 _).sub (h1 _)

private theorem integral_coord (t : ℝ≥0) (i : X) : ∫ z, z t i ∂wienerMeasure X = 0 := by
  have h := (isStandard_wienerMeasure X).increment i 0 t bot_le
  have hm : Measurable fun z : WienerPath X => z t i - z 0 i := (measurable_eval_coord t i).sub (measurable_eval_coord 0 i)
  have h1 : ∫ z, (z t i - z 0 i) ∂wienerMeasure X = 0 := by
    rw [← integral_map (μ := wienerMeasure X) hm.aemeasurable (f := fun y : ℝ => y) (by fun_prop), h, integral_id_gaussianReal]
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [start_wienerMeasure X] with z hz
  simp [hz]

/-- The Brownian motion is a Gaussian motion with the covariance `1 dt`. -/
private theorem isGaussianMotion [DecidableEq X] : ChainEquation.IsGaussianMotion (fun _ => (1 : Matrix X X ℝ)) (fun t (w : WienerPath X) y => w t.toNNReal y) (wienerMeasure X) where
  continuous w := continuous_pi fun y => ((PiLp.continuous_apply 2 (fun _ : X => ℝ) y).comp w.continuous).comp continuous_real_toNNReal
  measurable t := measurable_pi_iff.2 fun y => measurable_eval_coord _ y
  gaussian := (isStandard_wienerMeasure X).gaussian.of_isGaussianProcess fun p => ⟨{(p.2, p.1.toNNReal)}, ContinuousLinearMap.proj ⟨(p.2, p.1.toNNReal), by simp⟩, fun _ => rfl⟩
  mean t x := integral_coord _ x
  cov u v hu hv y z := by
    have hs := isStandard_wienerMeasure X
    have h1 := covariance_eq_sub (hs.memLp_two u.toNNReal y) (hs.memLp_two v.toNNReal z)
    rw [integral_coord, zero_mul, sub_zero] at h1
    refine h1.symm.trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    by_cases hyz : y = z
    · subst hyz
      rw [hs.covariance_same, Matrix.one_apply_eq, mul_one, Real.coe_toNNReal u hu, Real.coe_toNNReal v hv]
    · rw [hs.covariance_ne _ _ _ _ hyz, Matrix.one_apply_ne hyz, mul_zero]

/-- The characteristic function of the noise. -/
private theorem charFun_frozenNoise [DecidableEq X] (B : Matrix X X ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (c : X → ℝ) :
    ∫ w, Complex.exp (((c ⬝ᵥ frozenNoise B σ w : ℝ) : ℂ) * Complex.I) ∂wienerMeasure X =
      Complex.exp ((-(1 / 2) * ((1 - Real.exp (-2 * σ)) * (c ⬝ᵥ ((Bᵀ * B) *ᵥ c))) : ℝ) : ℂ) := by
  let a (t : ℝ) (y : X) : ℝ := √2 * Real.exp (-(σ - t)) * (B *ᵥ c) y
  have ha (y : X) : ContDiff ℝ 1 fun t => a t y := by
    unfold a
    fun_prop
  have hd (y : X) (t : ℝ) : deriv (fun u => a u y) t = a t y := by
    have h1 : HasDerivAt (fun t : ℝ => -(σ - t)) 1 t := by simpa only [neg_neg] using ((hasDerivAt_id' t).const_sub σ).fun_neg
    have h2 := (h1.exp.const_mul √2).mul_const ((B *ᵥ c) y)
    rw [mul_one] at h2
    exact h2.deriv
  have h := ChainEquation.charFun_integral (isGaussianMotion (X := X)) (fun y z => continuous_const) ha le_rfl hσ
  have e1 (w : WienerPath X) : c ⬝ᵥ frozenNoise B σ w =
      ∑ y, (a σ y * (w σ.toNNReal y - w (0 : ℝ).toNNReal y) - ∫ u in (0 : ℝ)..σ, deriv (fun u => a u y) u * (w u.toNNReal y - w (0 : ℝ).toNNReal y)) := by
    have h1 (y : X) : ∫ u in (0 : ℝ)..σ, deriv (fun u => a u y) u * (w u.toNNReal y - w (0 : ℝ).toNNReal y) =
        √2 * (B *ᵥ c) y * ∫ u in (0 : ℝ)..σ, Real.exp (-(σ - u)) * (w u.toNNReal y - w 0 y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hd, a, Real.toNNReal_zero]
      ring
    have h2 : a σ = fun y => √2 * (B *ᵥ c) y := by
      funext y
      simp only [a, sub_self, neg_zero, Real.exp_zero, mul_one]
    rw [Finset.sum_congr rfl fun y _ => congrArg (a σ y * (w σ.toNNReal y - w (0 : ℝ).toNNReal y) - ·) (h1 y), h2, Real.toNNReal_zero]
    simp only [frozenNoise, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∫ r in (0 : ℝ)..σ, ∑ z, a r z * ∑ y, a r y * (1 : Matrix X X ℝ) y z = (1 - Real.exp (-2 * σ)) * (c ⬝ᵥ ((Bᵀ * B) *ᵥ c)) := by
    have h1 (r : ℝ) : ∑ z, a r z * ∑ y, a r y * (1 : Matrix X X ℝ) y z = (2 * Real.exp (-2 * (σ - r))) * (c ⬝ᵥ ((Bᵀ * B) *ᵥ c)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z (fun y _ hy => by rw [Matrix.one_apply_ne hy, mul_zero]) (fun hz => absurd (Finset.mem_univ z) hz), Matrix.one_apply_eq, mul_one]
      have h2 : Real.exp (-2 * (σ - r)) = Real.exp (-(σ - r)) * Real.exp (-(σ - r)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
      rw [h2]
      simp only [a]
      linear_combination (Real.exp (-(σ - r)) ^ 2 * (B *ᵥ c) z ^ 2) * h3
    simp only [h1]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have h4 (r : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (-2 * (σ - r))) (2 * Real.exp (-2 * (σ - r))) r := by
      have h5 : HasDerivAt (fun r : ℝ => -2 * (σ - r)) 2 r := by simpa using ((hasDerivAt_id r).const_sub σ).const_mul (-2)
      simpa only [mul_comm] using h5.exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h4 r) ((by fun_prop : Continuous fun r : ℝ => 2 * Real.exp (-2 * (σ - r))).intervalIntegrable _ _)]
    simp
  rw [e2] at h
  simp only [e1]
  exact h

private theorem charFun_centredGaussian [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (c : X → ℝ) :
    ∫ z, Complex.exp (((c ⬝ᵥ z : ℝ) : ℂ) * Complex.I) ∂centredGaussian S = Complex.exp ((-(1 / 2) * (c ⬝ᵥ (S *ᵥ c)) : ℝ) : ℂ) := by
  have h := charFun_multivariateGaussian (μ := 0) hS (WithLp.toLp 2 c)
  rw [charFun_apply, inner_zero_right] at h
  rw [centredGaussian, integral_map (WithLp.measurable_ofLp 2 _).aemeasurable (by fun_prop)]
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  · congr 1
    push_cast
    ring

/-- **The law of the noise**: the Gaussian law with the covariance `(1 - e^{-2σ}) Bᵀ B`. -/
theorem map_frozenNoise [DecidableEq X] (B : Matrix X X ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (wienerMeasure X).map (frozenNoise B σ) = (centredGaussian (Bᵀ * B)).map fun z => √(1 - Real.exp (-2 * σ)) • z := by
  have hS : (Bᵀ * B).PosSemidef := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self B
  have hν : IsProbabilityMeasure (centredGaussian (Bᵀ * B)) := (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_ofLp 2 _).aemeasurable).2 inferInstance
  have hm := measurable_frozenNoise B σ
  have hm' : Measurable fun z : X → ℝ => √(1 - Real.exp (-2 * σ)) • z := by fun_prop
  have hp : IsProbabilityMeasure ((wienerMeasure X).map (frozenNoise B σ)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hp' : IsProbabilityMeasure ((centredGaussian (Bᵀ * B)).map fun z => √(1 - Real.exp (-2 * σ)) • z) :=
    (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let c : X → ℝ := fun x => L (Pi.single x 1)
  have hL (v : X → ℝ) : L v = c ⬝ᵥ v := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm, dotProduct, c]
  have h1 : 0 ≤ 1 - Real.exp (-2 * σ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable (by fun_prop), integral_map hm'.aemeasurable (by fun_prop)]
  have e (z : X → ℝ) : c ⬝ᵥ (√(1 - Real.exp (-2 * σ)) • z) = (√(1 - Real.exp (-2 * σ)) • c) ⬝ᵥ z := by rw [dotProduct_smul, smul_dotProduct]
  simp only [hL, e]
  rw [charFun_frozenNoise B hσ, charFun_centredGaussian hS, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, Real.mul_self_sqrt h1, smul_eq_mul]

end Phi44Eps.Proofs.FrozenDrift
