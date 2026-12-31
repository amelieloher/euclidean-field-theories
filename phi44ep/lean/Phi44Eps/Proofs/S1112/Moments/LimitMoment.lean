module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.S1112.Moments.Kernel
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S1112.Moments.RemoveCutoff
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# The second moment in the scaling limit, from the uniqueness of the fixed point

Paper `paper/phi44eps.tex`, lines 3829–3843. "`Φ(f)` has the same bound" (line 3843) is a statement about the literal limit `scalingLaw₁ ε f`; it can be read only if the laws of `Φ_R(f)` converge
as `R → ∞`. The convergence comes from Proposition 10.1: here its first part `FixedPointUniqueness.partFunctional.Stmt` is a hypothesis.

* `tendsto_laplace`: if `W_R(q)` converges for every `q ∈ C_c(ℝ³)`, then `E[e^{Φ_R(f)}]` converges (lines 3829–3837), by Lemma 11.1.
* `secondMoment_of_laplace`: if the Laplace transforms converge, the bound passes to the limit. No hypothesis on the fixed point.
* `rescaledSecondMoment_of_uniqueness`: (e.scal.second) with both parts, from Proposition 10.1.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ScalingMoments

variable {ε : ℝ} {f : Space → ℝ}

/-- `(f^{1/ℓ})^{ℓR} = f^R` (line 3765). -/
private theorem unitSource_dilateTest (ε : ℝ) (f : Space → ℝ) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ) : unitSource ε (ℓ * R) (dilateTest ε ℓ⁻¹ f) = unitSource ε R f := by
  funext x
  have e1 : (ℓ * R) ^ (-((3 + alphaExp ε) / 2)) * ℓ⁻¹ ^ (-((3 + alphaExp ε) / 2)) = R ^ (-((3 + alphaExp ε) / 2)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have e2 : (ℓ⁻¹)⁻¹ • scaledSite (ℓ * R) x = scaledSite R x := by
    rw [scaledSite, scaledSite, smul_smul]
    congr 1
    field_simp
  rw [unitSource, unitSource, dilateTest, e2, ← mul_assoc, e1]

private theorem isCc_dilateTest (ε : ℝ) (hf : IsCc f) {s : ℝ} (hs : 0 < s) : IsCc (dilateTest ε s f) := by
  refine ⟨continuous_const.mul (hf.1.comp (continuous_const_smul _)), ?_⟩
  exact (hf.2.comp_smul (inv_ne_zero hs.ne')).mul_left

private theorem isCc_const_mul (hf : IsCc f) (t : ℝ) : IsCc fun x => t * f x := ⟨continuous_const.mul hf.1, hf.2.mul_left⟩

/-- The Laplace transforms of `Φ_R(f)` converge if the functionals `W_R` do (lines 3829–3837). -/
private theorem tendsto_laplace {c R₀ : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hcut : ∀ R ℓ : ℝ, 1 ≤ R → 1 ≤ ℓ → R₀ ≤ ℓ * R →
      |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε 1) - Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalCutLaw ε 1 (ℓ * R) 0)| ≤
        c * ℓ ^ (-((3 - alphaExp ε) / 2)))
    (hf : IsCc f) (hW : ∀ q : Space → ℝ, IsCc q → ∃ w : ℝ, Tendsto (fun R : ℝ => runningW ε 1 (criticalMass ε 1) R q) atTop (𝓝 w)) :
    ∃ w : ℝ, Tendsto (fun R : ℝ => Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε 1)) atTop (𝓝 w) := by
  have hα := alphaExp_mem hε
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun η hη => ?_)
  -- the length `ℓ`
  have hpow : Tendsto (fun ℓ : ℝ => c * ℓ ^ (-((3 - alphaExp ε) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (3 - alphaExp ε) / 2)).const_mul c
  obtain ⟨ℓ, hℓη, hℓ⟩ := ((hpow.eventually_lt_const (by positivity : 0 < η / 4)).and (eventually_ge_atTop 1)).exists
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  obtain ⟨w, hw⟩ := hW _ (isCc_dilateTest ε hf (inv_pos.2 hℓ0))
  have hw' : Tendsto (fun R : ℝ => runningW ε 1 (criticalMass ε 1) (ℓ * R) (dilateTest ε ℓ⁻¹ f)) atTop (𝓝 w) := hw.comp (tendsto_id.const_mul_atTop hℓ0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hw' (η / 4) (by positivity)).and ((eventually_ge_atTop 1).and (eventually_ge_atTop R₀)))
  have key (R : ℝ) (hR : N ≤ R) : |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε 1) - w| < η / 2 := by
    obtain ⟨h1, h2, h3⟩ := hN R hR
    have h4 := hcut R ℓ h2 hℓ (h3.trans (le_mul_of_one_le_left (zero_le_one.trans h2) hℓ))
    have e : Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalCutLaw ε 1 (ℓ * R) 0) = runningW ε 1 (criticalMass ε 1) (ℓ * R) (dilateTest ε ℓ⁻¹ f) := by
      simp only [runningW, unitSource_dilateTest ε f (one_pos.trans_le h2) hℓ0, rescaledField]
    rw [e] at h4
    rw [Real.dist_eq] at h1
    refine (abs_sub_le _ (runningW ε 1 (criticalMass ε 1) (ℓ * R) (dilateTest ε ℓ⁻¹ f)) w).trans_lt ?_
    linarith
  refine ⟨N, fun R hR => ?_⟩
  rw [Real.dist_eq]
  have h1 := key R hR
  have h2 := key N le_rfl
  rw [abs_sub_comm] at h2
  linarith [abs_sub_le (Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε 1)) w (Real.log (∫ φ, Real.exp (rescaledField ε N f φ) ∂criticalLaw ε 1))]

/-- If the Laplace transforms of `Φ_R(f)` converge, then the bound of the second moments holds for the limit law (line 3843). -/
private theorem secondMoment_of_laplace {a B : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hfa : SupportedInCube a f)
    (hB : ∀ R : ℝ, 1 ≤ R → ∫ φ, rescaledField ε R f φ ^ 2 ∂criticalLaw ε 1 ≤ B)
    (hL : ∀ t : ℝ, ∃ w : ℝ, Tendsto (fun R : ℝ => ∫ φ, Real.exp (rescaledField ε R (fun x => t * f x) φ) ∂criticalLaw ε 1) atTop (𝓝 w)) :
    Integrable (fun y => y ^ 2) (scalingLaw₁ ε f) ∧ ∫ y, y ^ 2 ∂scalingLaw₁ ε f ≤ B := by
  have hgb := (susceptibilityThresholdDivergence ε hε 1 one_pos).1
  have hE : HasExpMoments (criticalLaw ε 1) := (absQuadratic_le hε hgb le_rfl ∅ 0).1
  have hP := hE.1
  let μ : ℝ → Measure (Fin 1 → ℝ) := fun R => rescaledLaw ε 1 R fun _ => f
  have hm {R : ℝ} (hR : 1 ≤ R) : Measurable fun φ (_ : Fin 1) => rescaledField ε R f φ := by
    refine Measurable.of_eval fun _ => ?_
    simp only [rescaledField_eq hfa hR]
    exact (GrowingSource.isLocal_linearSum _ _).continuous.measurable
  have hI {R : ℝ} (hR : 1 ≤ R) {G : (Fin 1 → ℝ) → ℝ} (hG : Continuous G) : ∫ y, G y ∂μ R = ∫ φ, G (fun _ => rescaledField ε R f φ) ∂criticalLaw ε 1 :=
    integral_map (hm hR).aemeasurable hG.aestronglyMeasurable
  have hμE {R : ℝ} (hR : 1 ≤ R) : HasExpMoments (μ R) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hm hR).aemeasurable).2 hP, fun s C => ?_⟩
    have hc : Continuous fun y : Fin 1 → ℝ => Real.exp (C * ∑ x ∈ s, |y x|) := by fun_prop
    refine (integrable_map_measure hc.aestronglyMeasurable (hm hR).aemeasurable).2 ?_
    have hi (c : ℝ) : Integrable (fun φ : Field => Real.exp (c * rescaledField ε R f φ)) (criticalLaw ε 1) := by
      refine ((GrowingSource.isLocal_exp_linearSum (testBox a R) fun x => c * unitSource ε R f x).integrable hE).congr (ae_of_all _ fun φ => ?_)
      simp only [rescaledField_eq hfa hR, linearSum, mul_sum, mul_assoc]
    refine ((hi (C * (s.card : ℝ))).add (hi (-(C * (s.card : ℝ))))).mono' (hc.measurable.comp (hm hR)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    simp only [Function.comp_apply, sum_const, nsmul_eq_mul, Real.norm_eq_abs, Real.abs_exp, Pi.add_apply]
    rcases abs_cases (rescaledField ε R f φ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [← mul_assoc]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [mul_neg, mul_neg, ← mul_assoc, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hlap (t : Fin 1 → ℝ) : ∃ w : ℝ, Tendsto (fun R => ∫ y, Real.exp (∑ x, t x * y x) ∂μ R) atTop (𝓝 w) := by
    obtain ⟨w, hw⟩ := hL (t 0)
    refine ⟨w, hw.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [hI hR (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun φ => congrArg Real.exp ?_)
    simp only [Fin.sum_univ_one, rescaledField, fieldPairing, ← tsum_mul_left, unitSource]
    exact tsum_congr fun x => by ring
  obtain ⟨ν, hν, hconv, -⟩ := convergenceFromLaplace (Fin 1) ℝ atTop μ ((eventually_ge_atTop 1).mono fun R hR => hμE hR) hlap
  -- the law of `Φ(f)` is `ν`
  have hνP := hν.1
  have hlaw : scalingLaw ε (fun _ : Fin 1 => f) = ν := by
    have h1 : Tendsto (fun R : ℝ => toFinite (rescaledLaw ε 1 R fun _ : Fin 1 => f)) atTop (𝓝 (⟨ν, inferInstance⟩ : FiniteMeasure (Fin 1 → ℝ))) := by
      refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
      have hF : ExpBounded F := ⟨‖F‖, fun z => (F.norm_coe_le_norm z).trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))⟩
      refine (hconv F F.continuous hF).2.2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hPR := (hμE hR).1
      have hfin : IsFiniteMeasure (rescaledLaw ε 1 R fun _ : Fin 1 => f) := by
        change IsFiniteMeasure (μ R)
        infer_instance
      have e : toFinite (rescaledLaw ε 1 R fun _ : Fin 1 => f) = ⟨rescaledLaw ε 1 R fun _ : Fin 1 => f, hfin⟩ := dite_eq_left hfin
      rw [e]
      rfl
    rw [scalingLaw, h1.limUnder_eq]
    rfl
  have hc : Continuous fun y : Fin 1 → ℝ => y 0 ^ 2 := by fun_prop
  have hexp : ExpBounded fun y : Fin 1 → ℝ => y 0 ^ 2 := by
    refine ⟨2, fun z => ?_⟩
    simp only [Fin.sum_univ_one]
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg (z 0))
    have h2 : Real.exp |z 0| ≤ Real.exp (2 * |z 0|) := Real.exp_le_exp.2 (by linarith [abs_nonneg (z 0)])
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (z 0)]
  obtain ⟨h1, -, h3⟩ := hconv _ hc hexp
  have h0 : Measurable fun y : Fin 1 → ℝ => y 0 := measurable_pi_apply 0
  have hsq : AEStronglyMeasurable (fun y : ℝ => y ^ 2) (Measure.map (fun y : Fin 1 → ℝ => y 0) ν) := (continuous_pow 2).aestronglyMeasurable
  rw [scalingLaw₁, hlaw]
  refine ⟨(integrable_map_measure hsq h0.aemeasurable).2 h1, ?_⟩
  rw [integral_map h0.aemeasurable hsq]
  refine le_of_tendsto h3 ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [hI hR hc]
  exact hB R hR

/-- Proposition 10.1 for the critical field with `g = 1`: `W_R(q)` converges as `R → ∞`. -/
private theorem exists_tendsto_runningW (h : FixedPointUniqueness.partFunctional.Stmt) : ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ q : Space → ℝ, IsCc q →
    Tendsto (fun R : ℝ => runningW ε 1 (criticalMass ε 1) R q) atTop (𝓝 (fixedW ε q)) := by
  obtain ⟨Cw, h1, C, h2⟩ := (h.and criticalMassFlowCritical).exists
  obtain ⟨K, -, ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, -, hK⟩ :=
    ((h1.and h2).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt q hq => tendsto_of_seq_tendsto fun N hN => ?_⟩
  obtain ⟨-, hgb, hw, -⟩ := h2 ε h0.le (hlt.trans_le (min_le_right _ _)) 1 one_pos
  have hlate : 0 < lateLength K.Rstar ε 1 := mul_pos (one_pos.trans_le hK) (Real.exp_pos _)
  refine (h1 ε h0 (hlt.trans_le (min_le_left _ _)) (fun _ => 1) (fun _ => criticalMass ε 1) (fun _ => ⊤) N
    ⟨fun _ => hgb, fun _ => hw.mono fun R hR => hR.1, hN.atTop_div_const hlate, ?_⟩).2.1 q hq
  simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  exact tendsto_const_nhds

end ScalingMoments

open Phi44Eps.Proofs.ScalingMoments

/-- **The second moment of an average** (e.scal.second, line 3841), from Proposition 10.1, first part (`p.fix.unique`, line 3341). The bound for `Φ_R(f)` does not use the hypothesis
(`exists_secondMoment_le`); the bound for `Φ(f)` uses it only for the existence of the limit that defines the law of `Φ(f)`. -/
theorem rescaledSecondMoment_of_uniqueness (h : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) : Phi44Eps.RescaledSecondMoment.Stmt := by
  obtain ⟨C, hC⟩ := exists_secondMoment_le
  obtain ⟨C', R₀, -, hcut⟩ := removeCutoff
  obtain ⟨ε₁, hε₁, hcut⟩ := hcut R₀ le_rfl
  obtain ⟨ε₂, hε₂, hW⟩ := exists_tendsto_runningW h
  refine ⟨C, min (min ε₁ ε₂) (1 / 5), by positivity, fun ε h0 hlt a M f hf hfa hM => ?_⟩
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (hlt.trans_le (min_le_right _ _)).le⟩
  have hlt' := hlt.trans_le (min_le_left _ _)
  have h1 := hC ε hε a M f hfa hM
  refine ⟨h1, secondMoment_of_laplace hε hfa (fun R hR => (h1 1 one_pos R hR).2) fun t => ?_⟩
  -- the Laplace transform at `t` is that of `t f` at one
  set b := max (max a (|t| * M)) 1
  have hq : IsCc fun x => t * f x := isCc_const_mul hf t
  have hqa : SupportedInCube b fun x => t * f x := fun x ⟨k, hk⟩ => by
    change t * f x = 0
    rw [hfa x ⟨k, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hk⟩, mul_zero]
  have hqM (x : Space) : |t * f x| ≤ b := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have key := hcut ε h0 (hlt'.trans_le (min_le_left _ _)) 1 one_pos b _ (le_max_right _ _) hq hqa hqM
  obtain ⟨w, hw⟩ := tendsto_laplace hε (fun R ℓ hR hℓ hr => (key R ℓ hR hℓ hr).2.2) hq fun q hq => ⟨_, hW ε h0 (hlt'.trans_le (min_le_right _ _)) q hq⟩
  refine ⟨Real.exp w, ((Real.continuous_exp.tendsto w).comp hw).congr' ?_⟩
  have hE : HasExpMoments (criticalLaw ε 1) := (absQuadratic_le hε (susceptibilityThresholdDivergence ε hε 1 one_pos).1 le_rfl ∅ 0).1
  have hP := hE.1
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop R₀] with R hR hR'
  exact Real.exp_log (integral_exp_pos (key R 1 hR le_rfl (by rwa [one_mul])).1)

end Phi44Eps.Proofs
