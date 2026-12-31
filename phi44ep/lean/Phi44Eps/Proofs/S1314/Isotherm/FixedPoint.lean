module

public import Phi44Eps.Statements.S1314.Isotherm
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.Lipschitz.Riemann
import Phi44Eps.Proofs.S1314.UniformField.Law
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The magnetisation at the fixed point

Paper `paper/phi44eps.tex`, lines 4837–4842. The uniform source `k` on `ℝ³` belongs to the uniform field `R^{-(3+α)/2} k` on the lattice. The mean of `⟨q^R,φ⟩` in this field is
`R^{(3-α)/2} M_R` times the lattice sum `R⁻³ ∑ₓ q(x/R)`, which converges to `∫ q`. By (e.fix.rate) the mean converges to `dW_*(k)[q]`. So the limit `m_*(k)` is `dW_*(k)[q] / ∫ q`, for one
fixed test function `q ≥ 0`.
-/

public section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Isotherm

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- A unit test at the origin with a positive integral. -/
private theorem exists_test : ∃ q : Space → ℝ, IsUnitTest 0 q ∧ 0 < ∫ z, q z := by
  let f : ContDiffBump (0 : Space) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ 2 f := f.contDiff
  have h (k : ℕ) (hk : k ≤ 2) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B :=
    (f.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous (hs.continuous_iteratedFDeriv (by exact_mod_cast hk))
  choose! b hb using h
  have hB : 0 < |b 0| + |b 1| + |b 2| + 1 := by positivity
  refine ⟨fun z => (|b 0| + |b 1| + |b 2| + 1)⁻¹ * f z, KernelNorm.unitTest_of_hasJet hB hs (fun z hz => ?_) (fun z k hk => (hb k hk z).trans ?_), ?_⟩
  · exact f.zero_of_le_dist (by rw [dist_eq_norm]; exact hz.le)
  · have h0 := abs_nonneg (b 0)
    have h1 := abs_nonneg (b 1)
    have h2 := abs_nonneg (b 2)
    interval_cases k
    · linarith [le_abs_self (b 0)]
    · linarith [le_abs_self (b 1)]
    · linarith [le_abs_self (b 2)]
  · rw [integral_const_mul]
    exact mul_pos (inv_pos.2 hB) (f.integral_pos (μ := volume))

/-- A constant is a source in `C²`. -/
private theorem isC2Source_const (k : ℝ) : IsC2Source fun _ => k := by
  refine ⟨contDiff_const, |k|, fun j _ i z => ?_⟩
  have h1 : |k| ≤ |k| * (1 + ‖z‖) := le_mul_of_one_le_right (abs_nonneg k) (by linarith [norm_nonneg z])
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [coordDeriv, iteratedFDeriv_zero_apply]
  · rw [coordDeriv, iteratedFDeriv_const_of_ne hj.ne']
    simpa using (abs_nonneg k).trans h1

/-- The first derivative of `W_R` at the uniform source `k`. -/
private theorem runningWDeriv_const (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {k : ℝ} (hk : 0 ≤ k) {q : Space → ℝ} (hq : HasCompactSupport q) :
    runningWDeriv ε g lam R (fun _ => k) ![q] =
      R ^ ((3 - alphaExp ε) / 2) * magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k) * FixedLipschitz.latticeForm R q (fun _ => 1) 0 := by
  have hh : 0 ≤ fieldAtLength ε R k := mul_nonneg (Real.rpow_nonneg hR.le _) hk
  obtain ⟨hex, -, hinv⟩ := uniformFieldLaw ε hε0 hε1 g lam hgb _ (.inr ⟨R, hR, rfl⟩) _ hh
  have hexp : HasExpMoments (latticeLaw ε g lam (cutKernel ε R) fun _ => fieldAtLength ε R k) := Sources.hasExpMoments_freeState hex
  have hint (x : Site) : Integrable (fun φ : Field => φ x) (latticeLaw ε g lam (cutKernel ε R) fun _ => fieldAtLength ε R k) := by
    simpa using Convergence.integrable_monomial hexp (fun _ : Fin 1 => x)
  have hmean (x : Site) : ∫ φ, φ x ∂(latticeLaw ε g lam (cutKernel ε R) fun _ => fieldAtLength ε R k) = magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k) := by
    have hshift : Measurable fun (φ : Field) (y : Site) => φ (y + x) := Measurable.of_eval fun y => measurable_pi_apply (y + x)
    have h1 := congrArg (fun μ : Measure Field => ∫ φ, φ 0 ∂μ) (hinv x)
    simp only at h1
    rw [integral_map hshift.aemeasurable (measurable_pi_apply (0 : Site)).aestronglyMeasurable] at h1
    simpa [magnetisation, fieldMean] using h1
  have hs := Transfer.finite_unitSource (ε := ε) hR hq
  have hs' : ∀ x ∉ hs.toFinset, unitSource ε R q x = 0 := fun x hx => by simpa using hx
  have h2 : runningWDeriv ε g lam R (fun _ => k) ![q] = ∫ φ, fieldPairing (unitSource ε R q) φ ∂(latticeLaw ε g lam (cutKernel ε R) fun _ => fieldAtLength ε R k) :=
    jointCumulant_fin_one _ _
  have h3 (φ : Field) : fieldPairing (unitSource ε R q) φ = ∑ x ∈ hs.toFinset, unitSource ε R q x * φ x :=
    tsum_eq_sum fun x hx => by rw [hs' x hx, zero_mul]
  have h4 : ∑ x ∈ hs.toFinset, unitSource ε R q x = R ^ (-((3 + alphaExp ε) / 2)) * ∑' x : Site, q (scaledSite R x) :=
    (tsum_eq_sum hs').symm.trans tsum_mul_left
  have h5 : R ^ (-((3 + alphaExp ε) / 2)) = R ^ ((3 - alphaExp ε) / 2) * R⁻¹ ^ 3 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  rw [h2]
  simp only [h3]
  rw [integral_finsetSum _ fun x _ => (hint x).const_mul _]
  simp only [integral_const_mul, hmean]
  rw [← sum_mul, h4, h5, FixedLipschitz.latticeForm]
  simp only [mul_one]
  ring

/-- `𝓔_R → 0` as `R → ∞`. -/
theorem tendsto_lateError {c₁ Rstar : ℝ} (hRs : 0 < Rstar) (h : 0 < rateExp c₁ ε) : Tendsto (lateError c₁ Rstar ε g) atTop (𝓝 0) := by
  have hL : 0 < lateLength Rstar ε g := mul_pos hRs (Real.exp_pos _)
  have h1 := ((tendsto_rpow_neg_atTop h).comp (tendsto_id.atTop_div_const hL)).const_mul (ε ^ 2)
  rw [mul_zero] at h1
  exact h1

end Isotherm

open Isotherm

/-- **The magnetisation at the fixed point** (line 4840). -/
theorem fixedPointMagnetisation_of (h1 : Phi44Eps.FixedPointRate.Stmt) (_h2 : Phi44Eps.FixedPointData.Stmt) (_h3 : Phi44Eps.FixedPointTaylor.Stmt)
    (_h4 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) (_h5 : Phi44Eps.FixedPointCumulants.Stmt) : Phi44Eps.FixedPointMagnetisation.Stmt := by
  obtain ⟨R₀, hR₀, H⟩ := h1
  obtain ⟨c₀, -, H⟩ := H R₀ le_rfl
  obtain ⟨ε₀, C, Ca, hε₀, H⟩ := H c₀ le_rfl
  obtain ⟨q, hq, hq0⟩ := exists_test
  have hqc : IsCc q := ⟨hq.contDiff.continuous, KernelNorm.unitTest_compact hq⟩
  refine ⟨min ε₀ (1 / 5), by positivity, fun ε h0 hε k hk => ⟨fixedWDeriv ε (fun _ => k) ![q] / ∫ z, q z, fun g hg => ?_⟩⟩
  obtain ⟨hϖ, H⟩ := H ε h0 (hε.trans_le (min_le_left _ _))
  obtain ⟨hwd, H⟩ := H g hg
  have hgb : IsFerroParam g (-criticalMass ε g) := ⟨hg, fun h => neg_pos.2 (hwd.criticalIsingMass h)⟩
  -- the derivative converges
  have hW : Tendsto (fun R => runningWDeriv ε g (criticalMass ε g) R (fun _ => k) ![q]) atTop (𝓝 (fixedWDeriv ε (fun _ => k) ![q])) := by
    have h2 := ((tendsto_lateError (g := g) hR₀ hϖ).const_mul (Ca 1)).mul_const ((1 + c2Amplitude (fun _ => k) 0) ^ 80)
    rw [mul_zero, zero_mul] at h2
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2)
    filter_upwards [eventually_ge_atTop (lateLength R₀ ε g)] with R hR
    have h3 := ((H R hR).2 _ (isC2Source_const k)).2 1 0 q q le_rfl (isLocalTest_one_iff.2 hq) (isLocalTest_one_iff.2 hq)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans h3
  -- the lattice sum converges
  have hS : Tendsto (fun R => FixedLipschitz.latticeForm R q (fun _ => 1) 0) atTop (𝓝 (∫ z, q z)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [FixedLipschitz.form_close (d := fun _ => (1 : ℝ)) hqc continuous_const ⟨1, fun v => by simp⟩ (half_pos hη)] with R hR
    have h3 := hR 0
    simp only [FixedLipschitz.continuumForm, mul_one, norm_zero, add_zero, one_pow] at h3
    exact h3.trans_lt (half_lt_self hη)
  refine (hW.div hS hq0.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0, hS.eventually_ne hq0.ne'] with R hR hne
  rw [Pi.div_apply, runningWDeriv_const h0.le (hε.le.trans (min_le_right _ _)) hgb hR hk.le hqc.2, mul_div_cancel_right₀ _ hne]

end Phi44Eps.Proofs
