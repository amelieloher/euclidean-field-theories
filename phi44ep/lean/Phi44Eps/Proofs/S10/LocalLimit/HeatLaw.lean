module

public import Phi44Eps.Statements.S10.Calculus
public import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The lattice and continuum heat laws

The kernels in paper line 3652 both have mass one. The unit-time Gaussian
density and its first two derivatives also satisfy the decay needed to
integrate the midpoint error against the weight of the configuration norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs.LocalLimit

open KernelNorm

public theorem probability_latticeHeatLaw (r : ℝ) : IsProbabilityMeasure (latticeHeatLaw r) := by
  have hp (x : Site) : 0 ≤ smoothingKernel r x := Kernels.heatKernel_nonneg (sq_nonneg r) x
  have hs : HasSum (smoothingKernel r) 1 := Kernels.hasSum_heatKernel (sq_nonneg r)
  constructor
  rw [latticeHeatLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

public theorem probability_heatLaw : IsProbabilityMeasure heatLaw := by
  constructor
  rw [heatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_heatKernel
      (Eventually.of_forall (spaceHeatKernel_nonneg 1))]
  have hf : spaceHeatKernel 1 = fun z =>
      (4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 4) * ‖z‖ ^ 2) := by
    funext z
    unfold spaceHeatKernel
    simp only [one_pow, mul_one]
    ring_nf
  rw [hf, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
    finrank_euclideanSpace, Fintype.card_fin,
    show Real.pi / (1 / 4) = 4 * Real.pi by ring,
    ← Real.rpow_add (by positivity)]
  norm_num

public theorem integral_heatLaw_eq (q : Space → ℝ) :
    ∫ v, q v ∂heatLaw = ∫ v, spaceHeatKernel 1 v * q v := by
  rw [heatLaw, integral_withDensity_eq_integral_toReal_smul
    KernelNorm.continuous_heatKernel.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (spaceHeatKernel_nonneg 1 _), smul_eq_mul]

public theorem hasSum_latticeHeatLaw (r : ℝ) {q : Space → ℝ}
    (hq : Integrable q (latticeHeatLaw r)) :
    HasSum (fun x => smoothingKernel r x * q (scaledSite r x)) (∫ v, q v ∂latticeHeatLaw r) := by
  unfold latticeHeatLaw at hq ⊢
  have hs := hasSum_integral_measure hq
  have hp (x : Site) : 0 ≤ smoothingKernel r x := Kernels.heatKernel_nonneg (sq_nonneg r) x
  simpa only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (hp _), smul_eq_mul] using hs

public theorem smooth_heatLaw_density : ContDiff ℝ 2 (spaceHeatKernel 1) := by
  unfold spaceHeatKernel
  exact contDiff_const.mul (((contDiff_id.norm_sq ℝ).div_const _).neg.exp)

private theorem jet_exp_norm_sq (z : Space) :
    HasJet (2 * (1 + ‖z‖) ^ 2 * Real.exp (-(‖z‖ ^ 2 / 4)))
      (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 4))) z := by
  intro k hk
  let f (z : Space) := -(‖z‖ ^ 2 / 4)
  have hf : ContDiff ℝ 2 f := ((contDiff_id.norm_sq ℝ).div_const 4).neg
  have hd : fderiv ℝ f = fun x => (-(1 / 2 : ℝ) • (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)) x := by
    funext x
    have H := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 4 : ℝ)).neg)
    have H' : HasFDerivAt f (-((1 / 4 : ℝ) • ((2 : ℕ) • (innerSL ℝ x)))) x := by
      refine H.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [f, Pi.neg_apply]
      ring
    rw [H'.fderiv]
    ext v
    simp
    ring
  have hn := norm_nonneg z
  have hD (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
      ‖iteratedFDeriv ℝ i f z‖ ≤ (1 + ‖z‖) ^ i := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hd]
      simp only [smul_apply, norm_smul, Real.norm_eq_abs, norm_neg, innerSL_apply_norm, pow_one]
      norm_num
      linarith
    · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hd,
        ContinuousLinearMap.fderiv, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) (abs_nonneg _)).trans ?_
      norm_num
      nlinarith only [hn, sq_nonneg ‖z‖]
  have hE (i : ℕ) (_ : i ≤ k) : ‖iteratedFDeriv ℝ i Real.exp (f z)‖ ≤ Real.exp (f z) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := norm_iteratedFDeriv_comp_le (N := 2) Real.contDiff_exp hf (by exact_mod_cast hk) z hE hD
  have h₁ : (k.factorial : ℝ) ≤ 2 := by interval_cases k <;> simp [Nat.factorial]
  have h₂ : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_right₀ (by linarith) hk
  have h₃ := Real.exp_pos (f z)
  refine h.trans ?_
  calc _ ≤ 2 * Real.exp (f z) * (1 + ‖z‖) ^ 2 := by gcongr
    _ = _ := by dsimp [f]; ring

private theorem exists_weighted_exponential (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 1 + v ≤ 4 * (1 + u) →
      (1 + u) ^ 2 * Real.exp (-u) ≤ K * ((1 + v) ^ n)⁻¹ := by
  let T : ℝ := ((2 + n).factorial : ℝ) * Real.exp 1
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T * 4 ^ n, by positivity, fun u v hu hv hbase => ?_⟩
  have hfact := Real.pow_div_factorial_le_exp (1 + u) (by positivity) (2 + n)
  rw [div_le_iff₀ (by positivity), Real.exp_add 1] at hfact
  have hn := mul_le_mul_of_nonneg_right hfact (Real.exp_pos (-u)).le
  have he : Real.exp 1 * Real.exp u * ↑(2 + n).factorial * Real.exp (-u) = T := by
    dsimp only [T]
    rw [show Real.exp 1 * Real.exp u * ↑(2 + n).factorial * Real.exp (-u) =
      (↑(2 + n).factorial * Real.exp 1) * (Real.exp u * Real.exp (-u)) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [he] at hn
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ (1 + u) ^ 2 * Real.exp (-u) * (4 * (1 + u)) ^ n := by gcongr
    _ = (1 + u) ^ (2 + n) * Real.exp (-u) * 4 ^ n := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

/-- Exponential decay of the density and its first two derivatives implies the
weight used for localisation of configuration tests. -/
public theorem exists_decay_envelopes :
    ∃ B : ℝ, 0 < B ∧ ∀ b z : Space, ‖z - b‖ ≤ 3 →
      Real.exp (-‖z‖) ≤ B * decay b ∧
      HasJet (B * decay b) (spaceHeatKernel 1) z := by
  obtain ⟨K, hK, hExp⟩ := exists_weighted_exponential 404
  let a := (4 * Real.pi) ^ (-(3 / 2) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨K + a * 2 * Real.exp 1 * K, by positivity, fun b z hbz => ?_⟩
  let u := ‖z‖
  have hu : 0 ≤ u := norm_nonneg _
  have hbase : 1 + ‖b‖ ≤ 4 * (1 + u) := by
    have h := norm_le_norm_add_norm_sub' b z
    rw [norm_sub_rev] at h
    linarith only [h, hbz, hu]
  have htail : (1 + u) ^ 2 * Real.exp (-u) ≤ K * decay b := by
    rw [decay_eq]
    exact hExp u ‖b‖ hu (norm_nonneg _) hbase
  have hdec := decay_nonneg b
  constructor
  · have hsq : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith only [hu])
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hsq).trans
      (htail.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hdec))
  · have hf : spaceHeatKernel 1 = a • (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 4))) := by
      funext v
      simp only [a, spaceHeatKernel, one_pow, mul_one, Pi.smul_apply, smul_eq_mul]
    have hexp : Real.exp (-(u ^ 2 / 4)) ≤ Real.exp 1 * Real.exp (-u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (u - 2)])
    intro k hk
    have hG : ContDiff ℝ 2 (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 4))) :=
      ((contDiff_id.norm_sq ℝ).div_const _).neg.exp
    rw [hf, iteratedFDeriv_const_smul_apply (hG.of_le (by exact_mod_cast hk)).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc a * ‖iteratedFDeriv ℝ k (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 4))) z‖
        ≤ a * (2 * (1 + u) ^ 2 * Real.exp (-(u ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (jet_exp_norm_sq z k hk) ha.le
      _ ≤ a * (2 * (1 + u) ^ 2 * (Real.exp 1 * Real.exp (-u))) := by gcongr
      _ = a * 2 * Real.exp 1 * ((1 + u) ^ 2 * Real.exp (-u)) := by ring
      _ ≤ a * 2 * Real.exp 1 * (K * decay b) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hK.le hdec]

end Phi44Eps.Proofs.LocalLimit
