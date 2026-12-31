module

public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Statements.S1112.ScalingStatements
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Moments.Tilted
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Limits.Family
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.Transfer.Values

/-!
# The first derivative of the functional `W_R`

Paper `paper/phi44eps.tex`, lines 3514–3534. For test functions `p, v ∈ C_c(ℝ³)` the function `t ↦ W_R(p + tv)` has the derivative `dW_R(p+tv)[v]`, the mean of `⟨v^R,φ⟩` under the law with the source `(p+tv)^R` (`hasDerivAt_runningW`).
By the influence of the source this mean is at most `C_a ‖v‖_∞ ‖h‖_∞ χ̄_R` (`abs_mean_le`; line 3530). `IsLaw` collects the hypotheses on one law.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedUnique

/-- The law with the parameters `ε, g, lam` at the length `R ≥ 1`, with a finite susceptibility. -/
structure IsLaw (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  flow : IsFlowParam ε g lam
  one_le : 1 ≤ R
  chi : cutSusceptibility ε g lam R < ⊤

/-- The mean of `⟨v^R,φ⟩` under the law with the source `h^R`: the first derivative of `W_R` at `h` in the direction `v`. -/
@[expose] noncomputable def mean (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h v : Space → ℝ) : ℝ :=
  ∫ φ, fieldPairing (unitSource ε R v) φ ∂cutLaw ε g lam R (unitSource ε R h)

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem mean_eq (h v : Space → ℝ) : mean ε g lam R h v = runningWDeriv ε g lam R h ![v] := by
  rw [runningWDeriv, logZDeriv, jointCumulant_fin_one, mean, Matrix.cons_val_zero]

theorem mean_eq_jetForm (h v : Space → ℝ) : mean ε g lam R h v = jetForm ε R (logZJet ε g lam R) 1 h fun _ => v := by
  rw [jetForm, logZJet, logZDeriv, jointCumulant_fin_one, mean]

theorem IsLaw.small (H : IsLaw ε g lam R) : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨H.flow.1, H.flow.2.1.trans (by norm_num)⟩

theorem IsLaw.param (H : IsLaw ε g lam R) : IsFerroParam g (-lam) := H.flow.2.2

theorem IsLaw.pos (H : IsLaw ε g lam R) : 0 < R := one_pos.trans_le H.one_le

theorem scaledChi_nonneg (H : IsLaw ε g lam R) : 0 ≤ scaledChi ε g lam R := mul_nonneg (Real.rpow_nonneg H.pos.le _) ENNReal.toReal_nonneg

theorem unitSource_add_smul (p v : Space → ℝ) (t : ℝ) : unitSource ε R (p + t • v) = unitSource ε R p + t • unitSource ε R v := by
  funext x
  simp only [unitSource, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem unitSource_zero : unitSource ε R 0 = 0 := by
  funext x
  simp only [unitSource, Pi.zero_apply, mul_zero]

theorem isSource_of_isCc (H : IsLaw ε g lam R) {h : Space → ℝ} (hh : IsCc h) : IsSource (unitSource ε R h) := by
  obtain ⟨M, hM⟩ := hh.2.exists_bound_of_continuous hh.1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * R ^ (-((3 + alphaExp ε) / 2)), fun x => (ScalingMoments.abs_unitSource_le hM H.one_le x).trans ?_⟩
  exact le_mul_of_one_le_right (mul_nonneg hM0 (Real.rpow_nonneg H.pos.le _)) (one_le_pow₀ (by linarith [show 0 ≤ siteNorm x from norm_nonneg _]))

/-- The law with a source in `C_c(ℝ³)` exists and has exponential moments. -/
theorem IsLaw.exists_law (H : IsLaw ε g lam R) {h : Space → ℝ} (hh : IsCc h) :
    LatticeLawExists ε g lam (cutKernel ε R) (unitSource ε R h) ∧ HasExpMoments (cutLaw ε g lam R (unitSource ε R h)) :=
  LogZ.cutLaw_exists H.small H.param H.pos H.chi (isSource_of_isCc H hh)

theorem isCc_zero : IsCc (0 : Space → ℝ) := ⟨continuous_zero, HasCompactSupport.zero⟩

theorem IsCc.add_smul {p v : Space → ℝ} (hp : IsCc p) (hv : IsCc v) (t : ℝ) : IsCc (p + t • v) :=
  ⟨hp.1.add (hv.1.const_smul t), hp.2.add (hv.2.smul_left (f := fun _ => t))⟩

theorem IsLaw.exists_zero (H : IsLaw ε g lam R) : LatticeLawExists ε g lam (cutKernel ε R) 0 ∧ HasExpMoments (cutLaw ε g lam R 0) := by
  simpa only [unitSource_zero] using H.exists_law isCc_zero

/-- A change of the source is a weight. -/
theorem cutLaw_add (H : IsLaw ε g lam R) {h v : Space → ℝ} (hh : IsCc h) (hv : IsCc v) :
    cutLaw ε g lam R (unitSource ε R h + unitSource ε R v) = (cutLaw ε g lam R (unitSource ε R h)).tilted (fieldPairing (unitSource ε R v)) := by
  have key := (sourceWeight.2 ε H.small g lam (ENNReal.ofReal R) (unitSource ε R h) (unitSource ε R v) H.param (ENNReal.ofReal_pos.2 H.pos)
    (LogZ.admissible_of_isSource (isSource_of_isCc H hh) H.chi H.pos) (Transfer.finite_unitSource H.pos hv.2)).2.2
  rwa [cutLawTop_ofReal ε g lam H.pos, cutLawTop_ofReal ε g lam H.pos] at key

theorem fieldPairing_smul (t : ℝ) (f φ : Field) : fieldPairing (t • f) φ = t * fieldPairing f φ := by
  simp only [fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem integrable_exp_mul (H : IsLaw ε g lam R) {h v : Space → ℝ} (hh : IsCc h) (hv : IsCc v) (t : ℝ) :
    Integrable (fun φ => Real.exp (t * fieldPairing (unitSource ε R v) φ)) (cutLaw ε g lam R (unitSource ε R h)) := by
  have hf := Transfer.finite_unitSource (ε := ε) H.pos hv.2
  have h1 := GrowingSource.isLocal_exp_linearSum hf.toFinset (t • unitSource ε R v)
  refine (h1.integrable (H.exists_law hh).2).congr (ae_of_all _ fun φ => ?_)
  beta_reduce
  rw [LogZ.fieldPairing_eq_support hf]
  simp only [linearSum, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- `d/dt W_R(p + tv) = dW_R(p + tv)[v]` (line 3516). -/
theorem hasDerivAt_runningW (H : IsLaw ε g lam R) {p v : Space → ℝ} (hp : IsCc p) (hv : IsCc v) (t : ℝ) :
    HasDerivAt (fun t : ℝ => runningW ε g lam R (p + t • v)) (mean ε g lam R (p + t • v) v) t := by
  set μ := cutLaw ε g lam R (unitSource ε R p) with hμ
  set X := fieldPairing (unitSource ε R v) with hX
  have hprob : IsProbabilityMeasure μ := (H.exists_law hp).2.1
  have hint (s : ℝ) : Integrable (fun φ => Real.exp (s * X φ)) μ := integrable_exp_mul H hp hv s
  have hmem : t ∈ interior (ProbabilityTheory.integrableExpSet X μ) := by
    rw [show ProbabilityTheory.integrableExpSet X μ = Set.univ from Set.eq_univ_of_forall hint, interior_univ]
    exact Set.mem_univ t
  have h1 : HasDerivAt (ProbabilityTheory.cgf X μ) (deriv (ProbabilityTheory.cgf X μ) t) t := (ProbabilityTheory.analyticAt_cgf hmem).differentiableAt.hasDerivAt
  have h2 : deriv (ProbabilityTheory.cgf X μ) t = mean ε g lam R (p + t • v) v := by
    rw [← ProbabilityTheory.integral_tilted_mul_self hmem, mean, unitSource_add_smul]
    have e : t • unitSource ε R v = unitSource ε R (t • v) := by
      funext x
      simp only [unitSource, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, cutLaw_add H hp ⟨hv.1.const_smul t, hv.2.smul_left (f := fun _ => t)⟩, ← e, funext (fieldPairing_smul t (unitSource ε R v))]
  rw [h2] at h1
  refine (h1.const_add (runningW ε g lam R p)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  have hp0 := cutLaw_add H isCc_zero hp
  rw [unitSource_zero, zero_add] at hp0
  have hZ : Integrable (fun φ => Real.exp (fieldPairing (unitSource ε R p) φ)) (cutLaw ε g lam R 0) := by
    simpa only [unitSource_zero, one_mul] using integrable_exp_mul H isCc_zero hp 1
  have hprob0 : IsProbabilityMeasure (cutLaw ε g lam R 0) := H.exists_zero.2.1
  have hZ0 := integral_exp_pos hZ
  have hm : 0 < ∫ φ, Real.exp (s * X φ) ∂μ := integral_exp_pos (hint s)
  beta_reduce
  rw [runningW, runningW, ProbabilityTheory.cgf, ProbabilityTheory.mgf, ← Real.log_mul hZ0.ne' hm.ne']
  congr 1
  rw [hμ, hp0, integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  beta_reduce
  have hs1 := Transfer.finite_unitSource (ε := ε) H.pos hp.2
  have hs2 := Transfer.finite_unitSource (ε := ε) H.pos hv.2
  have e1 : fieldPairing (unitSource ε R (p + s • v)) φ = fieldPairing (unitSource ε R p) φ + s * X φ := by
    rw [unitSource_add_smul, hX, ← fieldPairing_smul]
    simp only [fieldPairing, Pi.add_apply, add_mul]
    refine Summable.tsum_add (summable_of_hasFiniteSupport (hs1.subset fun x hx hx' => hx (by simp only [hx', zero_mul]))) ?_
    exact summable_of_hasFiniteSupport (hs2.subset fun x hx hx' => hx (by simp only [Pi.smul_apply, hx', smul_zero, zero_mul]))
  rw [e1, Real.exp_add, smul_eq_mul]
  field_simp

/-- `dW_R(0) = 0`, by the symmetry `φ ↦ -φ`. -/
theorem mean_zero (H : IsLaw ε g lam R) (v : Space → ℝ) : mean ε g lam R 0 v = 0 := by
  have h1 := spinFlip.2 g (-lam) _ H.param (Sources.isInteractionKernel_cut H.small lam (ENNReal.ofReal_pos.2 H.pos))
  have h2 : (cutLaw ε g lam R 0).map (fun φ => -φ) = cutLaw ε g lam R 0 := by
    rw [← cutLawTop_ofReal ε g lam H.pos]
    exact h1
  rw [mean, unitSource_zero]
  have h3 : ∫ φ, fieldPairing (unitSource ε R v) φ ∂cutLaw ε g lam R 0 = ∫ φ, fieldPairing (unitSource ε R v) (-φ) ∂cutLaw ε g lam R 0 := by
    conv_lhs => rw [← h2]
    exact (MeasurableEquiv.neg Field).measurableEmbedding.integral_map _
  have h4 (φ : Field) : fieldPairing (unitSource ε R v) (-φ) = -fieldPairing (unitSource ε R v) φ := by
    simp only [fieldPairing, Pi.neg_apply, mul_neg, tsum_neg]
  simp only [h4, integral_neg] at h3
  linarith

/-- The influence of a bounded source on the mean. -/
theorem abs_mean_le (H : IsLaw ε g lam R) {a A B : ℝ} {h v : Space → ℝ} (hh : IsCc h) (hA : ∀ x, |h x| ≤ A) (hv : SupportedInCube a v) (hB : ∀ x, |v x| ≤ B) :
    |mean ε g lam R h v| ≤ 27 * max a 1 ^ 3 * B * A * scaledChi ε g lam R := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hR := H.pos
  have hRt := ENNReal.ofReal_pos.2 hR
  set s := ScalingMoments.testBox a R with hs
  set A' := A * R ^ (-((3 + alphaExp ε) / 2)) with hA'
  have hA0' : 0 ≤ A' := mul_nonneg hA0 (Real.rpow_nonneg hR.le _)
  have e (φ : Field) : fieldPairing (unitSource ε R v) φ = linearSum s (unitSource ε R v) φ := ScalingMoments.rescaledField_eq hv H.one_le φ
  have hz : AdmissibleSource ε g lam (ENNReal.ofReal R) 0 := by
    have := LogZ.admissible_of_isSource (isSource_of_isCc H isCc_zero) H.chi hR
    rwa [unitSource_zero] at this
  have key := (sourceInfluence.2 ε H.small g lam (ENNReal.ofReal R) (unitSource ε R h) 0 H.param hRt (LogZ.admissible_of_isSource (isSource_of_isCc H hh) H.chi hR) hz
    s (fieldPairing (unitSource ε R v)) (fun x => |unitSource ε R v x|) fun φ φ' => by
      simpa only [e] using GrowingSource.lipschitz_linearSum s (unitSource ε R v) φ φ').2.2
  have h0 := mean_zero H v
  rw [mean, unitSource_zero] at h0
  rw [cutLawTop_ofReal ε g lam hR, cutLawTop_ofReal ε g lam hR, h0, sub_zero] at key
  have h1 (x : Site) : ∑' z : Site, ENNReal.ofReal |unitSource ε R v x| * ENNReal.ofReal (pairMoment (cutLaw ε g lam R 0) x z) * ENNReal.ofReal |unitSource ε R h z - (0 : Field) z| ≤
      ENNReal.ofReal (|unitSource ε R v x| * A' * cutChi ε g lam R) := by
    calc _ ≤ ∑' z : Site, ENNReal.ofReal |unitSource ε R v x| * ENNReal.ofReal A' * ENNReal.ofReal (pairMoment (cutLaw ε g lam R 0) x z) := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          rw [mul_right_comm]
          refine mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
          rw [Pi.zero_apply, sub_zero]
          exact ScalingMoments.abs_unitSource_le hA H.one_le z
      _ = _ := by
          have h2 := Limits.tsum_pair_eq H.small H.param hRt x
          rw [cutLawTop_ofReal ε g lam hR, chiTop_ofReal ε g lam hR] at h2
          rw [ENNReal.tsum_mul_left, h2, cutChi, ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hA0'), ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal H.chi.ne]
  have h2 := key.trans (sum_le_sum fun x _ => h1 x)
  have h3 (x : Site) : 0 ≤ |unitSource ε R v x| * A' * cutChi ε g lam R := mul_nonneg (mul_nonneg (abs_nonneg _) hA0') ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h3 x, ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun x _ => h3 x), ← sum_mul, ← sum_mul] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ScalingMoments.sum_abs_unitSource_le hB H.one_le) hA0') ENNReal.toReal_nonneg).trans_eq ?_)
  have e3 : R ^ ((3 - alphaExp ε) / 2) * R ^ (-((3 + alphaExp ε) / 2)) = R ^ (-alphaExp ε) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  rw [scaledChi, ← e3, hA']
  simp only [cutChi]
  ring

end Phi44Eps.Proofs.FixedUnique
