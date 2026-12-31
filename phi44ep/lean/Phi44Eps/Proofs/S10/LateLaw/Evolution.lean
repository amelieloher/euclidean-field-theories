module

public import Phi44Eps.Proofs.S10.LateLaw.Bounds
public import Phi44Eps.Proofs.S7.Bounds.Profile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Evolution.Evolution
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S10.LateLaw.Equation
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Norms.Proof
import Phi44Eps.Proofs.S7.Norms.Trees
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# The norm of `E_{4,R}` at late lengths

Paper `paper/phi44eps.tex`, lines 3656–3667. On an interval of lengths where the coupling is at most `γ` the measure `E_{4,R}` solves (e.fix.evolution) with `b = 1/2` and a forcing of norm `C γ²`, and both have total
mass zero. The gap of Lemma 10.6 (iii) gives `‖E_{4,R}‖ ≤ C ((R/R₀)^{-1/2} γ + γ²)`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LateFixed

open NormFlow Present

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r₀ θ R₁ : ℝ} {m : ℕ}

/-! ### Total masses and norms -/

theorem mass_lattice {w : (Fin m → Site) → ℝ} (hw : Summable fun x : PinnedFamily Site m => |w x.1|) : latticeMeasure R w Set.univ = shapeMass w := by
  rw [← LatticeOps.integral_indicator_set _ MeasurableSet.univ]
  refine (LatticeOps.integral_atoms hw (fun x : PinnedFamily Site m => fun i => scaledSite R (x.1 i)) (measurable_one.indicator MeasurableSet.univ) (LatticeOps.abs_indicator_le _)).trans ?_
  exact tsum_congr fun x => by rw [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]

/-- `‖·‖` of a lattice measure. -/
theorem exists_configNorm_lattice (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (R : ℝ) (w : (Fin m → Site) → ℝ), shapeSum R w ≠ ⊤ → configNorm (latticeMeasure R w) ≤ C * shapeSum R w := by
  obtain ⟨C, hC⟩ := kernelCalculusNorms m hm
  exact ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun R w hw => (hC _).2.trans (mul_le_mul' le_rfl (configNormOne_lattice_le hw))⟩

private theorem siteLaw_norm {q : Site → ℝ} : displacementNormOne (siteLaw R q) ≤ siteSum R q := by
  rw [displacementNormOne, siteLaw, lintegral_sum_measure]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl

private theorem step_of_siteSum (hR : 0 < R) {q : Site → ℝ} (h : siteSum R q ≠ ⊤) : StepMoment q := by
  refine (summable_of_ofReal (A := ENNReal.ofReal (1 + R) * siteSum R q) (fun v => mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (siteNorm_nonneg v)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) ?_).1
  rw [siteSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => ?_
  rw [mul_left_comm, siteWeight, ENNReal.ofReal_mul (abs_nonneg (q v)), ← ENNReal.ofReal_mul (show 0 ≤ 1 + R by positivity)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have h0 := siteNorm_nonneg v
  have h1 : 1 ≤ 1 + ‖scaledSite R v‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by norm_num : 400 ≠ 0)) (by positivity))
  rw [norm_scaled hR]
  have h2 : R * (R⁻¹ * siteNorm v) = siteNorm v := mul_inv_cancel_left₀ hR.ne' _
  have h3 : 0 ≤ R⁻¹ * siteNorm v := by positivity
  nlinarith

/-! ### The evolution -/

private theorem continuousAt_unitConfig (hR : 0 < R) (x : Fin m → Site) : ContinuousAt (fun r => unitConfig r x) R :=
  (continuousAt_inv₀ hR.ne').smul continuousAt_const

/-- The facts at one length. -/
private theorem at_length (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hh : InRange θ r₀ ε g lam R₁) (hR : R ∈ Set.Icc r₀ R₁) (hS : Sizes C ε g lam R) :
    0 < R ∧ cutSusceptibility ε g lam R < ⊤ ∧ (∀ x, 0 ≤ jumpWeight ε g lam R x) ∧ HasSum (jumpWeight ε g lam R) 1 ∧ StepMoment (jumpWeight ε g lam R) := by
  obtain ⟨hR1, hχ, -, hs, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  exact ⟨hR0, hχ, siteConv_nonneg hs.profile.1 hK0, hasSum_siteConv hs.profile.1 hK0 hs.profile.2 (hasSum_kernel R), step_of_siteSum hR0 (ne_top_of_le_ne_top hC hS.jump)⟩

private theorem isKernelEvolution (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hh : InRange θ r₀ ε g lam R₁) (hS : ∀ R ∈ Set.Icc r₀ R₁, Sizes C ε g lam R) {R₀ R' : ℝ} (h0 : r₀ ≤ R₀)
    (hR' : R' ≤ R₁) :
    IsKernelEvolution C.toReal (1 / 2) R₀ R' (fun r => alphaExp ε * runningMass ε g lam r) (fun r => ε + 4 * massLoop ε g lam r) (fun r => siteLaw r (jumpWeight ε g lam r))
      (fun r => latticeMeasure r (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ)) fun r => latticeMeasure r (quarticForcing ε g lam r) := by
  have hI {r : ℝ} (hr : r ∈ Set.Icc R₀ R') : r ∈ Set.Icc r₀ R₁ := ⟨h0.trans hr.1, hr.2.trans hR'⟩
  have hA {r : ℝ} (hr : r ∈ Set.Icc R₀ R') := at_length hθ h1 hC hh (hI hr) (hS r (hI hr))
  have hB {r : ℝ} (hr : r ∈ Set.Icc R₀ R') := hh.at hθ h1 (hI hr)
  have hp := hh.param
  have hG {r : ℝ} (hr : r ∈ Set.Icc R₀ R') : ENNReal.ofReal (runningCoupling ε g lam r) ≤ 1 := ENNReal.ofReal_le_one.2 (hB hr).2.2.2.2.2.1
  refine ⟨fun r hr => (hB hr).2.2.2.2.2.2.2.2.1, fun r hr => (hB hr).2.2.2.2.2.2.2.2.2.trans (by norm_num), fun r hr => ?_, fun r hr => ?_, fun F hF r hr => ?_, ?_, fun r hr => ?_, fun r hr => ?_,
    fun F hF ⟨A, hFA⟩ => ?_, fun F hF => ?_⟩
  · have h2 := (hB hr).2.2.2.2.2.2.2.1
    have h3 := hp.2.1
    linarith
  · obtain ⟨-, -, a, b, -⟩ := hA hr
    refine ⟨siteLaw_probability a b, ?_⟩
    rw [ENNReal.ofReal_toReal hC]
    exact siteLaw_norm.trans (hS r (hI hr)).jump
  · obtain ⟨a, b, c, d, e⟩ := hA hr
    exact (quartic_equation hp a b c d e hF).hasDerivWithinAt
  · refine ⟨C.toReal, fun r hr => ?_⟩
    rw [ENNReal.ofReal_toReal hC]
    have h2 : shapeSum r (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ) ≤ C := (hS r (hI hr)).quartic.trans (mul_le_of_le_one_right zero_le (hG hr))
    have h3 : shapeSum r (quarticForcing ε g lam r) ≤ C := (hS r (hI hr)).forcing.trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (hG hr)))
    exact ⟨(configNormOne_lattice_le (ne_top_of_le_ne_top hC h2)).trans h2, (configNormOne_lattice_le (ne_top_of_le_ne_top hC h3)).trans h3⟩
  · obtain ⟨a, b, -⟩ := hA hr
    exact (continuousAt_const.mul (mass_continuousAt hp a b)).continuousWithinAt
  · obtain ⟨a, b, -⟩ := hA hr
    exact (continuousAt_const.add (continuousAt_const.mul (massLoop_continuousAt hp a b))).continuousWithinAt
  · have h2 : ContinuousOn (fun r => ∑' x, jumpWeight ε g lam r x * F (scaledSite r x)) (Set.Icc R₀ R') := fun r hr => by
      obtain ⟨a, b, -⟩ := hA hr
      refine (((jump_dominated hp a b).mul_bounded (F := fun r x => F (scaledSite r x)) (fun x => ?_) (C := A) (Eventually.of_forall fun r x => hFA _)).continuousAt).continuousWithinAt
      exact hF.continuousAt.comp ((continuousAt_inv₀ a.ne').smul continuousAt_const)
    refine h2.congr fun r hr => ?_
    obtain ⟨-, -, a, b, -⟩ := hA hr
    exact integral_siteLaw a b.summable hF.measurable hFA
  · obtain ⟨A, hFA⟩ := hF.bounded
    have hFc := hF.contDiff.continuous
    have h2 : ContinuousOn (fun r => ∑' x : PinnedFamily Site 4, quarticForcing ε g lam r x.1 * F (unitConfig r x.1)) (Set.Icc R₀ R') := fun r hr => by
      obtain ⟨a, b, -⟩ := hA hr
      have h3 (x : PinnedFamily Site 4) : ContinuousAt (fun s => F (unitConfig s x.1)) r := ContinuousAt.comp (g := F) hFc.continuousAt (continuousAt_unitConfig a x.1)
      have h4 : ∀ᶠ s in 𝓝 r, ∀ x : PinnedFamily Site 4, |F (unitConfig s x.1)| ≤ A := Eventually.of_forall fun s x => (hFA _).1
      exact ((forcing_dominated hp a b).mul_bounded h3 h4).continuousAt.continuousWithinAt
    refine h2.congr fun r hr => ?_
    obtain ⟨a, b, -⟩ := hA hr
    exact LatticeOps.integral_atoms (forcing_dominated hp a b).summable.abs (fun x : PinnedFamily Site 4 => unitConfig r x.1) hFc.measurable fun z => (hFA z).1

/-! ### The bound -/

private theorem integral_factor {R₀ R : ℝ} (h0 : 0 < R₀) (hR : R₀ ≤ R) : ∫⁻ r in Set.Ioc R₀ R, ENNReal.ofReal ((R / r) ^ (1 / 2 - 1 : ℝ) / r) ≤ 2 := by
  have hR0 : 0 < R := h0.trans_le hR
  have e (r : ℝ) (hr : r ∈ Set.Ioc R₀ R) : (R / r) ^ (1 / 2 - 1 : ℝ) / r = R ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ) := by
    have hr0 : 0 < r := h0.trans hr.1
    rw [Real.div_rpow hR0.le hr0.le, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, div_div, div_eq_mul_inv, ← Real.rpow_add_one hr0.ne', ← Real.rpow_neg hr0.le]
    norm_num
  have hi : IntervalIntegrable (fun r : ℝ => R ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) volume R₀ R := (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  rw [setLIntegral_congr_fun measurableSet_Ioc fun r hr => congrArg ENNReal.ofReal (e r hr),
    ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hi)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => by have := h0.trans hr.1; positivity)),
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : R ^ (-(1 / 2) : ℝ) * R ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hR0]; norm_num
  have h3 : 0 ≤ R ^ (-(1 / 2) : ℝ) * R₀ ^ (1 / 2 : ℝ) := by positivity
  rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num]
  calc _ = 2 * (R ^ (-(1 / 2) : ℝ) * R ^ (1 / 2 : ℝ)) - 2 * (R ^ (-(1 / 2) : ℝ) * R₀ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 2 := by rw [h2]; linarith

/-- `‖E_{4,R}‖ ≤ C ((R/R₀)^{-1/2} γ + γ²)` if the coupling is at most `γ` on `[R₀,R]`. -/
theorem exists_quartic_gap (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R₀ R γ : ℝ, r₀ ≤ R₀ → R₀ ≤ R → R ≤ R₁ →
    (∀ r ∈ Set.Icc R₀ R, runningCoupling ε g lam r ≤ γ) →
      configNorm (latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)) ≤ C * (ENNReal.ofReal ((R / R₀) ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal γ + ENNReal.ofReal γ ^ 2) := by
  obtain ⟨C, hC, hsize⟩ := exists_sizes hθ h1
  obtain ⟨N, hN, hnorm⟩ := exists_configNorm_lattice 4 (by norm_num)
  obtain ⟨D, hD, hev⟩ := kernelCalculusEvolution 4 (by norm_num) C.toReal
  refine ⟨ENNReal.ofReal D * (N * C) * 2, by finiteness, fun {ε g lam R₁} hh R₀ R γ h0 hR hR₁ hγ => ?_⟩
  have h00 : 0 < R₀ := one_pos.trans_le (h1.trans h0)
  have hS := hsize hh
  have hI {r : ℝ} (hr : r ∈ Set.Icc R₀ R) : r ∈ Set.Icc r₀ R₁ := ⟨h0.trans hr.1, hr.2.trans hR₁⟩
  have hA {r : ℝ} (hr : r ∈ Set.Icc R₀ R) := at_length hθ h1 hC hh (hI hr) (hS r (hI hr))
  have hstart : R₀ ∈ Set.Icc R₀ R := ⟨le_rfl, hR⟩
  have hE4 {r : ℝ} (hr : r ∈ Set.Icc R₀ R) : configNorm (latticeMeasure r (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ)) ≤ N * C * ENNReal.ofReal γ := by
    have h := (hS r (hI hr)).quartic
    refine (hnorm r _ (ne_top_of_le_ne_top (by finiteness) h)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hγ r hr))))
  have hF4 {r : ℝ} (hr : r ∈ Set.Icc R₀ R) : configNorm (latticeMeasure r (quarticForcing ε g lam r)) ≤ N * C * ENNReal.ofReal γ ^ 2 := by
    have h := (hS r (hI hr)).forcing
    refine (hnorm r _ (ne_top_of_le_ne_top (by finiteness) h)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl ?_))
    gcongr
    exact hγ r hr
  have hzero : latticeMeasure R₀ (quarticRemainder ε g lam R₀ : (Fin 4 → Site) → ℝ) Set.univ = 0 := by
    obtain ⟨a, b, -⟩ := hA hstart
    rw [mass_lattice (quarticRemainder_momentLip hh.param a b).hasMoment.self_of_nhds.summable.abs, shapeMass_quarticRemainder hh.param a b]
  have hzero' (r : ℝ) (hr : r ∈ Set.Icc R₀ R) : latticeMeasure r (quarticForcing ε g lam r) Set.univ = 0 := by
    obtain ⟨a, b, -⟩ := hA hr
    rw [mass_lattice (forcing_dominated hh.param a b).summable.abs, mass_eq_zero (remainderNorms ε g lam r hh.param a b).2.2.1]
  have h := ((hev (1 / 2) R₀ R _ _ _ _ _ h00 hR (isKernelEvolution hθ h1 hC hh hS h0 hR₁)).2 hzero hzero').1 R ⟨hR, le_rfl⟩
  refine h.trans ?_
  have h2 : ∫⁻ r in Set.Ioc R₀ R, ENNReal.ofReal ((R / r) ^ (1 / 2 - 1 : ℝ) / r) * configNorm (latticeMeasure r (quarticForcing ε g lam r)) ≤ 2 * (N * C * ENNReal.ofReal γ ^ 2) := by
    refine (setLIntegral_mono' measurableSet_Ioc fun r hr => mul_le_mul' le_rfl (hF4 ⟨hr.1.le, hr.2⟩)).trans ?_
    rw [lintegral_mul_const' _ _ (by finiteness)]
    exact mul_le_mul' (integral_factor h00 hR) le_rfl
  refine (add_le_add (mul_le_mul' le_rfl (hE4 hstart)) (mul_le_mul' le_rfl h2)).trans ?_
  rw [ENNReal.ofReal_mul hD.le, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, mul_add]
  refine add_le_add ?_ (le_of_eq (by ring))
  calc _ = ENNReal.ofReal D * (N * C) * 1 * (ENNReal.ofReal ((R / R₀) ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal γ) := by ring
    _ ≤ _ := by gcongr; exact one_le_two

end Phi44Eps.Proofs.LateFixed
