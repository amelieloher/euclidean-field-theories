module

public import Phi44Eps.Statements.S9.BackwardPath
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.SmoothNoise.Targets
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The noise of the backward path exists

The noise accumulated between `R` and `r` has the covariance `∫_r^R Q_u du/u` (`paper/phi44eps.tex`, lines 3185 and 3232). The kernel `Q_u/u` has a nonnegative spectral density: `(2π)⁻³ α d_u e^{-u²ω₀(p)}/u` on the Brillouin zone
for the lattice, and `(2π)⁻³ α d_u e^{-u²|p|²}/u` on `ℝ³`. So the noise is a process of `SmoothNoise.Stmt`, on the lattice restricted to the lattice points.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs

namespace PathPosed

/-- The amplitude `(2π)⁻³ α d_u / u` of the spectral density. -/
private noncomputable def specAmplitude (ε u : ℝ) : ℝ := (2 * Real.pi)⁻¹ ^ 3 * (alphaExp ε * cutMass ε u) / u

private theorem specAmplitude_nonneg {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {u : ℝ} (hu : 0 < u) : 0 ≤ specAmplitude ε u := by
  have h1 := (FreeField.cutMass_pos (ε := ε) (by linarith [hε.2]) hu).le
  have h2 : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  unfold specAmplitude
  positivity

private theorem continuousOn_specAmplitude (ε : ℝ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (specAmplitude ε) (Icc a b) := by
  have h0 : ∀ u ∈ Icc a b, u ≠ 0 := fun u hu => (ha.trans_le hu.1).ne'
  unfold specAmplitude cutMass
  refine ContinuousOn.div (continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.div_const ?_ _))) continuousOn_id h0
  exact continuousOn_id.rpow_const fun u hu => Or.inl (h0 u hu)

/-- A process with regular samples and the given spectral density is a noise of the backward path. -/
private theorem exists_noise {X : Type} (B : BackwardSystem X) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ ≤ R) (ν : Measure Space) [SigmaFinite ν]
    {s : Space → ℝ} (hs : Measurable s) (hs0 : ∀ p, 0 ≤ s p) (hint : ∀ k : ℕ, Integrable (fun p => (1 + ‖p‖) ^ k * Real.exp (-(R₀ ^ 2 * s p))) ν)
    (hB : ∀ u ∈ Icc R₀ R, ∀ x y, B.kernel u x y / u = ∫ p, specAmplitude ε u * Real.exp (-(u ^ 2 * s p)) * Real.cos ⟪p, B.pos x - B.pos y⟫ ∂ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : Ω → ℝ → X → ℝ), B.IsNoise R₀ R M P := by
  classical
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_specAmplitude ε (b := R) hR₀)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA R₀ ⟨le_rfl, hR⟩)
  let W : ℝ → Space → ℝ := fun u p => (Icc R₀ R).indicator (specAmplitude ε) u * Real.exp (-(u ^ 2 * s p))
  have hWu {u : ℝ} (hu : u ∈ Icc R₀ R) (p : Space) : W u p = specAmplitude ε u * Real.exp (-(u ^ 2 * s p)) := by simp only [W, indicator_of_mem hu]
  have hWm : Measurable (Function.uncurry W) := by
    have h1 : Measurable (specAmplitude ε) := by
      unfold specAmplitude cutMass
      fun_prop
    exact ((h1.indicator measurableSet_Icc).comp measurable_fst).mul ((((measurable_fst.pow_const 2).mul (hs.comp measurable_snd)).neg).exp)
  have hW0 (u : ℝ) (p : Space) : 0 ≤ W u p :=
    mul_nonneg (indicator_nonneg (fun u hu => specAmplitude_nonneg hε (hR₀.trans_le hu.1)) u) (Real.exp_pos _).le
  have hWK : ∀ u ∈ Icc R₀ R, ∀ k : ℕ, Integrable (fun p => (1 + ‖p‖) ^ k * W u p) ν ∧
      ∫ p, (1 + ‖p‖) ^ k * W u p ∂ν ≤ A * ∫ p, (1 + ‖p‖) ^ k * Real.exp (-(R₀ ^ 2 * s p)) ∂ν := by
    intro u hu k
    have hle (p : Space) : (1 + ‖p‖) ^ k * W u p ≤ A * ((1 + ‖p‖) ^ k * Real.exp (-(R₀ ^ 2 * s p))) := by
      rw [hWu hu, mul_left_comm]
      refine mul_le_mul ((le_abs_self _).trans (hA u hu)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (by positivity) hA0
      have h1 : R₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hR₀.le hu.1 2
      linarith [mul_le_mul_of_nonneg_right h1 (hs0 p)]
    have hi := (hint k).const_mul A
    have hi' : Integrable (fun p => (1 + ‖p‖) ^ k * W u p) ν := by
      refine hi.mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
      · exact (by fun_prop : Measurable fun p : Space => (1 + ‖p‖) ^ k).mul (hWm.comp measurable_prodMk_left)
      · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hW0 u p))]
        exact hle p
    refine ⟨hi', ?_⟩
    rw [← integral_const_mul]
    exact integral_mono hi' hi hle
  obtain ⟨C, hC⟩ := smoothNoise (fun k => A * ∫ p, (1 + ‖p‖) ^ k * Real.exp (-(R₀ ^ 2 * s p)) ∂ν) (R - R₀)
  obtain ⟨Ω, mΩ, P, M, -, -, hG, h0, hcov, hsm, hct, -, hgr⟩ := hC R₀ R hR le_rfl ν W hWm hW0 hWK
  have hcd (k : ℕ) (i : Fin k → Fin 3) (f : Space → ℝ) (z : Space) : |coordDeriv i f z| ≤ ‖iteratedFDeriv ℝ k f z‖ := by
    have h := (iteratedFDeriv ℝ k f z).le_opNorm fun j => EuclideanSpace.single (i j) (1 : ℝ)
    simpa [coordDeriv] using h
  refine ⟨Ω, mΩ, P, fun ω r x => M ω r (B.pos x), ⟨⟨?_, fun r hr x => h0 r hr _, fun r hr r' hr' x y => ?_, .of_forall fun ω x => ?_⟩, ?_⟩⟩
  · exact hG.comp_right fun p : Icc R₀ R × X => ((p.1, B.pos p.2) : Icc R₀ R × Space)
  · have h1 : cov[fun ω => M ω r (B.pos x), fun ω => M ω r' (B.pos y); P] = ∫ ω, M ω r (B.pos x) * M ω r' (B.pos y) ∂P := by
      simp only [covariance, h0 r hr, h0 r' hr', sub_zero]
    refine h1.trans ((hcov (r, B.pos x) (r', B.pos y) hr hr').trans ?_)
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (max_le hr.2 hr'.2)] at hu
    have hu' : u ∈ Icc R₀ R := ⟨hr.1.trans ((le_max_left _ _).trans hu.1), hu.2⟩
    simp only [hWu hu']
    exact (hB u hu' x y).symm
  · have h := (hct ω 0).comp (f := fun r => (r, B.pos x)) (s := Icc R₀ R) (by fun_prop) fun r hr => ⟨hr, mem_univ _⟩
    have h' := (continuousMultilinearCurryFin0 ℝ Space ℝ).continuous.comp_continuousOn h
    refine h'.congr fun r _ => ?_
    simp
  · filter_upwards [hgr] with ω hω
    choose c hc using hω
    refine ⟨M ω, fun r hr => ⟨hsm ω r hr 2, fun x => rfl⟩, fun k _ i => ?_, |c 0| + |c 1| + |c 2|, fun r hr k hk i z => ?_⟩
    · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space) ℝ fun j => EuclideanSpace.single (i j) (1 : ℝ)).continuous.comp_continuousOn (hct ω k)
    · refine (hcd k i _ z).trans ((hc k r hr z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      interval_cases k
      · linarith [le_abs_self (c 0), abs_nonneg (c 1), abs_nonneg (c 2)]
      · linarith [le_abs_self (c 1), abs_nonneg (c 0), abs_nonneg (c 2)]
      · linarith [le_abs_self (c 2), abs_nonneg (c 0), abs_nonneg (c 1)]

private theorem integrable_gauss {c : ℝ} (hc : 0 < c) (k : ℕ) : Integrable fun p : Space => (1 + ‖p‖) ^ k * Real.exp (-(c * ‖p‖ ^ 2)) := by
  have h4 : Integrable fun p : Space => (1 + ‖p‖) ^ (-(4 : ℝ)) := integrable_one_add_norm (by simp; norm_num)
  refine (h4.const_mul ((k + 4).factorial * Real.exp (1 + 1 / (4 * c)))).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
  have h1 : 0 < 1 + ‖p‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 := Real.pow_div_factorial_le_exp (1 + ‖p‖) h1.le (k + 4)
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : ‖p‖ - c * ‖p‖ ^ 2 ≤ 1 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * ‖p‖ - 1)]
  have h5 : (1 + ‖p‖) ^ (4 : ℝ) = (1 + ‖p‖) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + ‖p‖) 4
  rw [h5]
  calc (1 + ‖p‖) ^ k * Real.exp (-(c * ‖p‖ ^ 2)) * (1 + ‖p‖) ^ 4 = (1 + ‖p‖) ^ (k + 4) * Real.exp (-(c * ‖p‖ ^ 2)) := by ring
    _ ≤ Real.exp (1 + ‖p‖) * (k + 4).factorial * Real.exp (-(c * ‖p‖ ^ 2)) := by gcongr
    _ = (k + 4).factorial * Real.exp (1 + ‖p‖ + -(c * ‖p‖ ^ 2)) := by rw [Real.exp_add (1 + ‖p‖)]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

private theorem momentumDot_eq_inner (p : Space) (x : Site) : momentumDot p x = ⟪p, siteToSpace x⟫ := by
  simp only [momentumDot, PiLp.inner_apply, siteToSpace, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end PathPosed

open PathPosed

/-- **Existence of the noise** of the backward path, in both situations (`paper/phi44eps.tex`, line 3185). -/
theorem backwardNoiseExists : Phi44Eps.BackwardNoiseExists.Stmt := by
  intro ε hε R₀ R hR₀ hR
  constructor
  · intro N g lam O
    refine exists_noise _ hε hR₀ hR volume (s := fun p => ‖p‖ ^ 2) (by fun_prop) (fun p => by positivity) (fun k => integrable_gauss (by positivity) k) fun u hu x y => ?_
    have hu0 : 0 < u := hR₀.trans_le hu.1
    change cutDensity ε u (x - y) / u = ∫ p, specAmplitude ε u * Real.exp (-(u ^ 2 * ‖p‖ ^ 2)) * Real.cos ⟪p, x - y⟫
    rw [FreeField.cutDensity_eq ε hu0]
    simp only [cutDensityFourier, specAmplitude, mul_assoc, integral_const_mul]
    ring
  · intro g lam
    have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) :=
      isFiniteMeasure_restrict.mpr Fourier.isCompact_brillouinZone.measure_lt_top.ne
    refine exists_noise _ hε hR₀ hR (volume.restrict brillouinZone) (s := lapSymbol) Fourier.continuous_lapSymbol.measurable
      (fun p => mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => sub_nonneg.2 (Real.cos_le_one _))) (fun k => ?_) fun u hu x y => ?_
    · have hc : Continuous fun p : Space => (1 + ‖p‖) ^ k * Real.exp (-(R₀ ^ 2 * lapSymbol p)) := by
        have := Fourier.continuous_lapSymbol
        fun_prop
      exact hc.continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone
    · change flowKernel ε u (x - y) / u = ∫ p in brillouinZone, specAmplitude ε u * Real.exp (-(u ^ 2 * lapSymbol p)) * Real.cos ⟪p, siteToSpace x - siteToSpace y⟫
      have hxy : siteToSpace x - siteToSpace y = siteToSpace (x - y) := by
        ext k
        simp [siteToSpace]
      simp only [hxy, flowKernel, smoothingKernel, heatKernel, laplaceKernel, specAmplitude, mul_assoc, integral_const_mul, momentumDot_eq_inner, neg_mul]
      ring

end Phi44Eps.Proofs
