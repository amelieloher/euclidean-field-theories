module

public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.Foundations.FerroContinuity.Law
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Partition.Torus
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S9.ChainEquation.Drift

/-!
# The derivative of the drift of the chain

Paper `paper/phi44eps.tex`, line 3018: "The derivative of the drift in (e.src.sde) is `α d_r K_r G_r(h_r)`", and "By Lemma 5.5(ii) they are entrywise at most the convolutions
`α d_u K_u G_u`". The matrix is `chainResponse`. In the time `t = log(R/u)` it is continuous in `(t,k)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Matrix

namespace Phi44Eps.Proofs.SourceTangent

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### The covariances -/

/-- The means of functions of the spins under `E_{u,k}`, `u = R e^{-t}`, are continuous in `(t,k)`. -/
private theorem continuous_integral (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {F : TorusField N → ℝ} (hF : Continuous F) (hFb : ExpBounded F) :
    Continuous fun p : ℝ × TorusField N => ∫ φ, F φ ∂torusCutLaw N ε g lam (R * Real.exp (-p.1)) p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hJ (x y : TorusSite N) : Tendsto (fun p : ℝ × TorusField N => torusMatrix N ε lam (torusCutKernel N ε (R * Real.exp (-p.1))) x y) (𝓝 p₀)
      (𝓝 (torusMatrix N ε lam (torusCutKernel N ε (R * Real.exp (-p₀.1))) x y)) := by
    have h1 := (Partition.hasDerivAt_torusCutKernel N hε (by linarith) (ChainEquation.length_pos hR p₀.1) (x - y)).continuousAt
    have h2 : Tendsto (fun p : ℝ × TorusField N => R * Real.exp (-p.1)) (𝓝 p₀) (𝓝 (R * Real.exp (-p₀.1))) := by
      have h : Continuous fun p : ℝ × TorusField N => R * Real.exp (-p.1) := by fun_prop
      exact h.tendsto p₀
    exact (tendsto_const_nhds.add (h1.tendsto.comp h2)).neg
  exact (ferroLawContinuous (TorusSite N) (ℝ × TorusField N) (𝓝 p₀) (fun _ => g) (fun _ => -lam) _ (fun p => p.2) g (-lam) _ p₀.2 (.of_forall fun _ => hg) hg
    tendsto_const_nhds (fun x y _ => hJ x y) (fun x => ((continuous_apply x).comp continuous_snd).tendsto p₀) (fun _ x => hJ x x)
    (fun h x => by simp only [h, ite_true]; exact tendsto_const_nhds) F hF hFb).2.2

private theorem fieldCov_eq (hg : IsFerroParam g (-lam)) (u : ℝ) (k : TorusField N) (x y : TorusSite N) :
    fieldCov (torusCutLaw N ε g lam u k) x y =
      ∫ φ, φ x * φ y ∂torusCutLaw N ε g lam u k - fieldMean (torusCutLaw N ε g lam u k) x * fieldMean (torusCutLaw N ε g lam u k) y := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam u k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  exact covariance_eq_sub (FieldCovariance.memLp_apply hg.1 _ _ _ x) (FieldCovariance.memLp_apply hg.1 _ _ _ y)

private theorem continuous_fieldCov (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (x y : TorusSite N) :
    Continuous fun p : ℝ × TorusField N => fieldCov (torusCutLaw N ε g lam (R * Real.exp (-p.1)) p.2) x y := by
  simp only [fieldCov_eq hg]
  exact (continuous_integral hε hε1 hg hR (F := fun φ => φ x * φ y) (by fun_prop) (expBounded_mul (FieldCovariance.expBounded_apply x) (FieldCovariance.expBounded_apply y))).sub
    ((ChainEquation.continuous_mean hε hε1 hg hR x).mul (ChainEquation.continuous_mean hε hε1 hg hR y))

/-- At zero source the spins have mean zero. -/
private theorem fieldMean_zero (hg : IsFerroParam g (-lam)) (u : ℝ) (x : TorusSite N) : fieldMean (torusCutLaw N ε g lam u 0) x = 0 := by
  have h1 : ∫ φ, φ x ∂torusCutLaw N ε g lam u 0 = ∫ φ, -φ x ∂torusCutLaw N ε g lam u 0 := by
    have h2 : (torusCutLaw N ε g lam u 0).map (fun φ => -φ) = torusCutLaw N ε g lam u (-0) := Sources.ferroLaw_map_neg hg.1 _ _ (0 : TorusField N)
    rw [neg_zero] at h2
    conv_lhs => rw [← h2]
    exact integral_map measurable_neg.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
  rw [integral_neg] at h1
  unfold fieldMean
  linarith

theorem fieldCov_zero_eq_pairMoment (hg : IsFerroParam g (-lam)) (u : ℝ) (x y : TorusSite N) :
    fieldCov (torusCutLaw N ε g lam u 0) x y = pairMoment (torusCutLaw N ε g lam u 0) x y := by
  rw [fieldCov_eq hg, fieldMean_zero hg, zero_mul, sub_zero, pairMoment]

theorem fieldCov_zero_eq_twoPoint (hg : IsFerroParam g (-lam)) (u : ℝ) (x : TorusSite N) :
    fieldCov (torusCutLaw N ε g lam u 0) x 0 = twoPoint (torusCutLaw N ε g lam u 0) x := by
  rw [fieldCov_zero_eq_pairMoment hg, pairMoment, twoPoint]
  simp only [mul_comm]

/-- Lemma 5.5(ii) for the laws `E_{u,k}` on the torus. -/
theorem fieldCov_bounds (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {u : ℝ} (hu : 0 < u) (k : TorusField N) (x y : TorusSite N) :
    0 ≤ fieldCov (torusCutLaw N ε g lam u k) x y ∧ fieldCov (torusCutLaw N ε g lam u k) x y ≤ fieldCov (torusCutLaw N ε g lam u 0) x y := by
  rw [fieldCov_zero_eq_pairMoment hg]
  exact (arbitraryFieldCovariance (TorusSite N) g (-lam) _ k hg (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨hε, hε1⟩ lam hu)).2.2 x y

theorem twoPoint_nonneg (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {u : ℝ} (hu : 0 < u) (x : TorusSite N) :
    0 ≤ twoPoint (torusCutLaw N ε g lam u 0) x := by
  rw [← fieldCov_zero_eq_twoPoint hg]
  exact (fieldCov_bounds hε hε1 hg hu 0 x 0).1

private theorem fieldCov_translate (u : ℝ) (a x y : TorusSite N) :
    fieldCov (torusCutLaw N ε g lam u 0) (x + a) (y + a) = fieldCov (torusCutLaw N ε g lam u 0) x y := by
  have h1 : (torusCutLaw N ε g lam u 0).map (fun φ x => φ (x + a)) = torusCutLaw N ε g lam u 0 := by
    refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) g (-lam) (torusMatrix N ε lam (torusCutKernel N ε u)) 0).trans ?_
    have e : (torusMatrix N ε lam (torusCutKernel N ε u)).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam (torusCutKernel N ε u) := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
    rw [e]
    rfl
  have hT : Measurable fun (φ : TorusField N) x => φ (x + a) := by fun_prop
  conv_rhs => rw [← h1]
  exact (covariance_map (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable hT.aemeasurable).symm

/-! ### The matrix `α d_u K_u G_u(k)` -/

theorem continuous_response (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) :
    Continuous fun p : ℝ × TorusField N => chainResponse N ε g lam (R * Real.exp (-p.1)) p.2 := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  unfold chainResponse
  exact (continuous_const.mul ((ChainEquation.continuous_cutMass ε hR).comp continuous_fst)).mul
    (continuous_finsetSum _ fun z _ => ((ChainEquation.continuous_smoothing R _).comp continuous_fst).mul (continuous_fieldCov hε hε1 hg hR z y))

private theorem rate_nonneg (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {u : ℝ} (hu : 0 < u) : 0 ≤ alphaExp ε * cutMass ε u :=
  mul_nonneg (by unfold alphaExp; linarith) (FreeField.cutMass_pos (by linarith) hu).le

theorem response_nonneg (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {u : ℝ} (hu : 0 < u) (k : TorusField N) (x y : TorusSite N) :
    0 ≤ chainResponse N ε g lam u k x y :=
  mul_nonneg (rate_nonneg hε hε1 hu) (Finset.sum_nonneg fun z _ => mul_nonneg (Kernels.torusHeatKernel_nonneg N (sq_nonneg u) _) (fieldCov_bounds hε hε1 hg hu k z y).1)

theorem response_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {u : ℝ} (hu : 0 < u) (k : TorusField N) (x y : TorusSite N) :
    chainResponse N ε g lam u k x y ≤ chainResponse N ε g lam u 0 x y :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (fieldCov_bounds hε hε1 hg hu k z y).2 (Kernels.torusHeatKernel_nonneg N (sq_nonneg u) _))
    (rate_nonneg hε hε1 hu)

theorem response_translate (u : ℝ) (a x y : TorusSite N) : chainResponse N ε g lam u 0 (x + a) (y + a) = chainResponse N ε g lam u 0 x y := by
  unfold chainResponse
  rw [← Equiv.sum_comp (Equiv.addRight a)]
  simp only [Equiv.coe_addRight, fieldCov_translate, add_sub_add_right_eq_sub]

/-- The first column of `α d_u K_u G_u`. -/
theorem response_zero_apply (hg : IsFerroParam g (-lam)) (u : ℝ) (x : TorusSite N) :
    chainResponse N ε g lam u 0 x 0 = alphaExp ε * cutMass ε u * ∑ z, torusSmoothingKernel N u (x - z) * twoPoint (torusCutLaw N ε g lam u 0) z := by
  simp only [chainResponse, fieldCov_zero_eq_twoPoint hg]

/-- The derivative of the drift in the source. -/
theorem hasFDerivAt_drift (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {u : ℝ} (hu : 0 < u) (k : TorusField N) :
    DifferentiableAt ℝ (chainDrift N ε g lam u) k ∧ ∀ x y, fderiv ℝ (chainDrift N ε g lam u) k (Pi.single y 1) x = chainResponse N ε g lam u k x y := by
  have hJ := ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) ⟨hε, hε1⟩ lam hu
  have hm (z : TorusSite N) := meanSourceDerivative (TorusSite N) g (-lam) _ hg hJ.1 (fun φ => φ z) (continuous_apply z)
    ⟨1, 1, fun φ => by linarith [norm_le_pi_norm φ z, norm_nonneg φ]⟩
  have hd (z : TorusSite N) : HasFDerivAt (fun k => fieldMean (torusCutLaw N ε g lam u k) z) (fderiv ℝ (fun k => fieldMean (torusCutLaw N ε g lam u k) z) k) k :=
    ((hm z).1.differentiable one_ne_zero k).hasFDerivAt
  have hD (x : TorusSite N) : HasFDerivAt (fun k => chainDrift N ε g lam u k x)
      ((alphaExp ε * cutMass ε u) • ∑ z, torusSmoothingKernel N u (x - z) • fderiv ℝ (fun k => fieldMean (torusCutLaw N ε g lam u k) z) k) k := by
    unfold chainDrift
    exact (HasFDerivAt.fun_sum fun z _ => (hd z).const_mul _).const_mul _
  have hF := hasFDerivAt_pi.2 hD
  refine ⟨hF.differentiableAt, fun x y => ?_⟩
  have h1 : fderiv ℝ (chainDrift N ε g lam u) k = _ := hF.fderiv
  rw [h1, ContinuousLinearMap.pi_apply, chainResponse]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [fieldCov, covariance_comm]
  exact ((hm z).2 k).2 y

end Phi44Eps.Proofs.SourceTangent
