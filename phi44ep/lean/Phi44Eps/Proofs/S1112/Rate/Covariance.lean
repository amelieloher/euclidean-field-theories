module

public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1112.Rate.CovCompare
import Phi44Eps.Proofs.S1112.Moments.Weighted
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Proposition 11.5, covariances

Paper lines 3948 and 4074–4098. Normalize the two tests, apply the
finite-length comparison, and pass to the scaling-limit law. The
normalization is removed before taking the limit.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open AverageRates ScalingMoments GrowingSource

private theorem normalize_test {a B : ℝ} {f : Space → ℝ} (ha : 1 ≤ a) (hB : 0 < B)
    (hf : ContDiff ℝ 2 f) (hs : SupportedInCube a f)
    (hb : ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    IsC2Test (3 * a) (B⁻¹ • f) := by
  refine ⟨(show ContDiff ℝ 2 (B⁻¹ • f) from hf.const_smul B⁻¹), ?_, ?_⟩
  · intro x hx
    change B⁻¹ • f x = 0
    apply smul_eq_zero_of_right B⁻¹
    apply hs
    by_contra hn
    push Not at hn
    have hsum : ‖x‖ ^ 2 = ∑ k, (x k) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [Real.norm_eq_abs, sq_abs]
    have hsq : ∑ k : Fin 3, (x k) ^ 2 ≤ 3 * a ^ 2 := by
      calc
        _ ≤ ∑ _k : Fin 3, a ^ 2 := Finset.sum_le_sum fun k _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hn k) 2
        _ = _ := by simp
    nlinarith [norm_nonneg x, sq_nonneg a]
  · intro i hi x
    rw [iteratedFDeriv_const_smul_apply (a := B⁻¹) (hf.of_le (by exact_mod_cast hi)).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hb i hi x) (by positivity)
         _ = 1 := inv_mul_cancel₀ hB.ne'
         _ ≤ _ := by linarith

private theorem scale_average {ε R a B : ℝ} (hR : 1 ≤ R) (hB : 0 < B)
    {f : Space → ℝ} (hf : SupportedInCube a f) (φ : Field) :
    rescaledField ε R f φ = B * rescaledField ε R (B⁻¹ • f) φ := by
  have hf' : SupportedInCube a (B⁻¹ • f) := fun x hx => by
    change B⁻¹ * f x = 0
    rw [hf x hx, mul_zero]
  rw [rescaledField_eq hf hR, rescaledField_eq hf' hR, linearSum, linearSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [unitSource, Pi.smul_apply, smul_eq_mul]
  field_simp [hB.ne']

private theorem covariance_converges {ε a : ℝ} {g : ℝ≥0∞} {f q : Space → ℝ}
    (hf : SupportedInCube a f) (hq : SupportedInCube a q)
    (h : ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R ![f,q]) atTop (scalingLaw ε ![f,q])) :
    Integrable (fun y => y 0 * y 1) (scalingLaw ε ![f,q]) ∧
    Tendsto (fun R : ℝ => ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε g)
      atTop (𝓝 (∫ y, y 0 * y 1 ∂scalingLaw ε ![f,q])) := by
  let F : (Fin 2 → ℝ) → ℝ := fun y => y 0 * y 1
  have hF : Continuous F := (continuous_apply 0).mul (continuous_apply 1)
  have hB : ExpBounded F := by
    refine ⟨1, fun y => ?_⟩
    simp only [F, abs_mul, Fin.sum_univ_two, one_mul, Real.exp_add]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.exp_nonneg _)
    · linarith [Real.add_one_le_exp |y 0|]
    · linarith [Real.add_one_le_exp |y 1|]
  obtain ⟨hi, -, ht⟩ := h F hF hB
  refine ⟨hi, ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hm : Measurable (fun (φ : Field) (i : Fin 2) => rescaledField ε R (![f,q] i) φ) := Measurable.of_eval fun i => by
    fin_cases i
    · change Measurable (rescaledField ε R f)
      rw [show rescaledField ε R f = linearSum (testBox a R) (unitSource ε R f) from funext (rescaledField_eq hf hR)]
      exact (isLocal_linearSum _ _).continuous.measurable
    · change Measurable (rescaledField ε R q)
      rw [show rescaledField ε R q = linearSum (testBox a R) (unitSource ε R q) from funext (rescaledField_eq hq hR)]
      exact (isLocal_linearSum _ _).continuous.measurable
  exact integral_map (μ := criticalLaw ε g) hm.aemeasurable hF.aestronglyMeasurable

theorem averageRateCovariance_of (h1 : Phi44Eps.ObservationCoupling.Stmt)
    (h2 : Phi44Eps.FixedPointRate.Stmt) (h3 : Phi44Eps.RescaledSecondMoment.Stmt)
    (h4 : Phi44Eps.ScalingLimitExists.Stmt) (_h5 : Phi44Eps.FixedPointLimits.partLipschitz.Stmt)
    (_h6 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) : Phi44Eps.AverageRate.partCovariance.Stmt := by
  obtain ⟨Cobs, co, Ro, hco, hRo, Hobs⟩ := h1
  obtain ⟨Rr, hRr, Hr⟩ := h2
  obtain ⟨Cχ, Rχ, εχ, hCχ, hRχ, hεχ, Hχ⟩ := exists_cutSusceptibility_le
  obtain ⟨Cm, εm, hεm, Hm⟩ := h3
  obtain ⟨εl, hεl, Hl⟩ := h4
  let Rb := max (max Ro Rr) Rχ
  have hRb1 : 1 ≤ Rb := hRχ.trans (le_max_right _ _)
  have hRb := one_pos.trans_le hRb1
  obtain ⟨cr, hcr, Hr⟩ := Hr Rb ((le_max_right _ _).trans (le_max_left _ _))
  let cb := max co cr
  have hcb : 0 < cb := hco.trans_le (le_max_left _ _)
  obtain ⟨εr, Cr, Ca, hεr, Hr⟩ := Hr cb (le_max_right _ _)
  obtain ⟨εo, hεo, Hobs⟩ := Hobs cb (le_max_left _ _) Rb ((le_max_left _ _).trans (le_max_left _ _))
  let εb := min (1 / 5) (min εχ (min εo (min εr (min εm εl))))
  have hεb : 0 < εb := by dsimp [εb]; positivity
  let W (a : ℝ) := 27 * a ^ 3 * a * Cχ
  let K (a : ℝ) := max (Cm a * a ^ 2) 0
  let J (a : ℝ) := max 1 (16 * Real.exp (2 * a * W a))
  let T (a : ℝ) := 4 * (4 * max (Cobs 2) 0 * W a ^ 2 * J a ^ 2) +
      2 * ((a ^ 2 * max (Ca a) 0) ^ 2 * ((2 + a) ^ 160 * (1 + max (Cobs 160) 0)))
  let C₀ (a : ℝ) := T a + K a + (T a + 1) / 2
  refine ⟨fun a => C₀ (3 * a), cb, Rb, hcb, hRb, fun c₁ hc₁ Rstar hRs => ⟨εb, hεb, ?_⟩⟩
  intro ε hε0 hεb' g hg a₀ B B' f q ha₀ hf hq hcf hcq hB hB' R hRg
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0.le, hεb'.le.trans (min_le_left _ _)⟩
  have heχ : ε < εχ := hεb'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heo : ε < εo := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have her : ε < εr := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hem : ε < εm := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hel : ε < εl := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hrate, Hr⟩ := Hr ε hε0 her
  obtain ⟨hw, Hr⟩ := Hr g hg
  have hgb : IsFerroParam g (-criticalMass ε g) := (susceptibilityThresholdDivergence ε hε g hg).1
  let A := lateLength Rb ε g
  let D := lateError cb Rb ε g
  have hApos : 0 < A := length_pos hRb
  have hRBA : Rb ≤ A := by
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ hε0).2 (by linarith [hε.2]))
    have hpl : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
    change Rb ≤ Rb * Real.exp (3 / ε * (Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal)))
    exact le_mul_of_one_le_right hRb.le (Real.one_le_exp (by positivity))
  have hRbase : A ≤ R := (length_mono hRs).trans hRg
  have h1r (r : ℝ) (hr : A ≤ r) : 1 ≤ r := hRb1.trans (hRBA.trans hr)
  have hDpos (r : ℝ) (hr : A ≤ r) : 0 < D r := by
    change 0 < ε ^ 2 * (r / A) ^ (-rateExp cb ε)
    exact mul_pos (pow_pos hε0 2) (Real.rpow_pos_of_pos (div_pos (hApos.trans_le hr) hApos) _)
  have hccf := cc_of_cube hf.continuous hcf
  have hccq := cc_of_cube hq.continuous hcq
  have hconv := (Hl ε hε0 hel).2.1 g hg 2 ![f,q] (fun i => by fin_cases i <;> assumption)
  obtain ⟨hlimI, hlim⟩ := covariance_converges hcf hcq hconv
  have hμ : HasExpMoments (criticalLaw ε g) := (ScalingMoments.absQuadratic_le hε hgb le_rfl ∅ 0).1
  have hi : Integrable (fun φ => rescaledField ε R f φ * rescaledField ε R q φ) (criticalLaw ε g) := by
    simp only [rescaledField_eq hcf (h1r R hRbase), rescaledField_eq hcq (h1r R hRbase)]
    exact ((isLocal_linearSum _ _).mul (isLocal_linearSum _ _)).integrable hμ
  refine ⟨hi, hlimI, ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  have hB0' : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 (by norm_num) 0)
  by_cases hb0 : B = 0 ∨ B' = 0
  · have hzero (r : ℝ) : ∫ φ, rescaledField ε r f φ * rescaledField ε r q φ ∂criticalLaw ε g = 0 := by
      rcases hb0 with h | h
      · have hz : f = 0 := funext fun x => by
          have := abs_le_of_jet hB x
          rw [h, abs_nonpos_iff] at this
          exact this
        simp [hz, rescaledField, unitSource, fieldPairing]
      · have hz : q = 0 := funext fun x => by
          have := abs_le_of_jet hB' x
          rw [h, abs_nonpos_iff] at this
          exact this
        simp [hz, rescaledField, unitSource, fieldPairing]
    have hlim0 : (∫ y, y 0 * y 1 ∂scalingLaw ε ![f,q]) = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun r => (hzero r).symm)
    rw [hzero R, hlim0, sub_self, abs_zero]
    rcases hb0 with h | h <;> simp [h]
  have hb : 0 < B := lt_of_le_of_ne hB0 (Ne.symm (not_or.mp hb0).1)
  have hb' : 0 < B' := lt_of_le_of_ne hB0' (Ne.symm (not_or.mp hb0).2)
  let a := 3 * a₀
  let F := B⁻¹ • f
  let Q := B'⁻¹ • q
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have ha0 := zero_le_one.trans ha
  have hF : IsC2Test a F := normalize_test ha₀ hb hf hcf hB
  have hQ : IsC2Test a Q := normalize_test ha₀ hb' hq hcq hB'
  have hweight (u : Space → ℝ) (hu : IsC2Test a u) (r : ℝ) (hr : A ≤ r) :
      ∑' z, influenceWeight ε g r a u z ≤ ENNReal.ofReal (W a) := by
    have hu := weight_mass_le hε hgb (h1r r hr) (abs_le_of_jet hu.2.2) hCχ (Hχ ε hε0 heχ g hg r ((le_max_right (max Ro Rr) Rχ).trans (hRBA.trans hr))) (a := a)
    simpa only [W, max_eq_left ha] using hu
  have hmom (u : Space → ℝ) (hu : IsC2Test a u) (r : ℝ) (hr : A ≤ r) :
      Integrable (fun φ => rescaledField ε r u φ ^ 2) (criticalLaw ε g) ∧
      ∫ φ, rescaledField ε r u φ ^ 2 ∂criticalLaw ε g ≤ K a := by
    have h := (Hm ε hε0 hem a a u ⟨hu.1.continuous, hu.isC2c.2⟩ (cube_of_test hu) (abs_le_of_jet hu.2.2)).1 g hg r (h1r r hr)
    exact ⟨h.1, h.2.trans (le_max_left _ _)⟩
  let u := a⁻¹ • F
  let v := a⁻¹ • Q
  have hu : IsLocalTest a 0 u := local_test_of_ball hF ha
  have hv : IsLocalTest a 0 v := local_test_of_ball hQ ha
  have hrbound (r : ℝ) (hr : A ≤ r) (h : Space → ℝ) (hh : IsC2Source h) :
      |runningWDeriv ε g (criticalMass ε g) r h ![u] - fixedWDeriv ε h ![u]| ≤ max (Ca a) 0 * D r * (1 + c2Amplitude h 0) ^ 80 ∧
      |runningWDeriv ε g (criticalMass ε g) r h ![v] - fixedWDeriv ε h ![v]| ≤ max (Ca a) 0 * D r * (1 + c2Amplitude h 0) ^ 80 ∧
      |runningWDeriv ε g (criticalMass ε g) r h ![u,v] - fixedWDeriv ε h ![u,v]| ≤ max (Ca a) 0 * D r * (1 + c2Amplitude h 0) ^ 80 := by
    have h1 := ((Hr r hr).2 h hh).2 a 0 u v ha hu hv
    have h2 := ((Hr r hr).2 h hh).2 a 0 v u ha hv hu
    have h3 : Ca a * D r * (1 + c2Amplitude h 0) ^ 80 ≤ max (Ca a) 0 * D r * (1 + c2Amplitude h 0) ^ 80 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hDpos r hr).le) (by positivity)
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (h1.trans h3),
      (le_add_of_nonneg_right (abs_nonneg _)).trans (h2.trans h3),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (h1.trans h3)⟩
  obtain ⟨Ω, m, P, η, hP, hηm, hη, hAmp, Hcouple⟩ := Hobs ε hε0 heo
  let L (r : ℝ) := ∫ φ, rescaledField ε r f φ * rescaledField ε r q φ ∂criticalLaw ε g
  let L₀ (r : ℝ) := ∫ φ, rescaledField ε r F φ * rescaledField ε r Q φ ∂criticalLaw ε g
  have hL (r : ℝ) (hr : A ≤ r) : L r = B * B' * L₀ r := by
    change (∫ φ, rescaledField ε r f φ * rescaledField ε r q φ ∂criticalLaw ε g) =
      B * B' * ∫ φ, rescaledField ε r F φ * rescaledField ε r Q φ ∂criticalLaw ε g
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    change rescaledField ε r f φ * rescaledField ε r q φ =
      B * B' * (rescaledField ε r F φ * rescaledField ε r Q φ)
    rw [scale_average (h1r r hr) hb hcf, scale_average (h1r r hr) hb' hcq]
    change (B * rescaledField ε r F φ) * (B' * rescaledField ε r Q φ) = _
    generalize rescaledField ε r F φ = x
    generalize rescaledField ε r Q φ = y
    ring
  have hpair (r s : ℝ) (hr : A ≤ r) (hs : A ≤ s) : |L r - L s| ≤ (C₀ a * B * B') * (D r + D s) := by
    obtain ⟨k, hkm, hkl, hk⟩ := Hcouple g hg r hr
    obtain ⟨k', hkm', hkl', hk'⟩ := Hcouple g hg s hs
    have hAmp' := (hAmp 160 (by norm_num) 0).trans (ENNReal.ofReal_le_ofReal (le_max_left (Cobs 160) 0))
    have hkr (z : Site) := (hk 2 (by norm_num) z).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left (Cobs 2) 0) (Real.rpow_nonneg (hDpos r hr).le _)))
    have hks (z : Site) := (hk' 2 (by norm_num) z).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left (Cobs 2) 0) (Real.rpow_nonneg (hDpos s hs).le _)))
    have h := compare_cov_on_coupling hηm hη hkm hkm' hε hgb (h1r r hr) (h1r s hs) hw hF hQ ha
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (by dsimp [W]; positivity)
      (hDpos r hr) (hDpos s hs) hAmp' hkr hks (hweight F hF r hr) (hweight Q hQ r hr)
      (hweight F hF s hs) (hweight Q hQ s hs) (hrbound r hr) (hrbound s hs) hkl hkl'
      (hmom F hF r hr).1 (hmom Q hQ r hr).1 (hmom F hF s hs).1 (hmom Q hQ s hs).1
      (hmom F hF r hr).2 (hmom Q hQ s hs).2
    rw [hL r hr, hL s hs, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B * B')]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by change B * B' * (C₀ a * (D r + D s)) = _; generalize C₀ a = K₀; ring)
  have hFin := limit_of_pair_bound hlim (error_tendsto hRb hrate) hpair R hRbase
  refine hFin.trans (mul_le_mul_of_nonneg_left (error_mono hRb hRs hc₁ hrate.le hRg) ?_)
  dsimp [C₀, T, K]
  positivity

end Phi44Eps.Proofs
