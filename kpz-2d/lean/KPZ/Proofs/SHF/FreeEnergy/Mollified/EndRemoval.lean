module

public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Fluctuations.Removal.OneStep
import KPZ.Proofs.Sec08.RemovalRatio.State
import KPZ.Proofs.Sec08.RemovalRatio.Transition
import KPZ.Proofs.Sec08.RemovalRatio.FrozenMoments
import KPZ.Proofs.Sec08.RemovalRatio.Conditional
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Common.NoiseRegions
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Removing the noise at the very ends of the path (Theorem 6.3, Step 2)

Source: `paper-shf/sections/06-fluctuations.tex:250` (Step 2 of the proof of Theorem 6.3
`t.moll`).

For a deterministic law of ends `μ`, a measurable set of times `I` and a measurable set `R` (in the
uses `R = [s, s + ε²]` or `[t - ε², t]`, which touch an end of the path and so are not the middle
half of an interval in `[s, t]`), the ratio `Ξ = M^I / M^{I ∖ R}` is `∫ 𝒲_{I ∩ R} d𝐏^{I∖R}`, where
the path law `𝐏^{I∖R}` is a function of the noise off `R` and the weight a function of the noise
during `R` (`Removal.ratio_revealed_kernel`, `Removal.slab_version`, `Removal.ratio_transition`).
So `E[Ξ] = 1`, and by Jensen's inequality `Ξ⁻¹ ≤ ∫ 𝒲_{I∩R}⁻¹ d𝐏^{I∖R}`, whence
`E[Ξ⁻¹] ≤ exp(w(0) |I ∩ R ∩ [s,t]|)` (the Gaussian computation `E[𝒲⁻¹] = e^{w(0)|J|}`). The paper
bounds the conditional second moment instead of the mean; the mean and the inverse moment suffice
for `‖log Ξ‖_p ≤ C(p)`, as in the proof of Lemma 6.1
(`KPZ.SHF.RemovalChain.one_step`). The two private lemmas of `Proofs/Foundations/TwoEnded.lean`
used here (Jensen for `x ↦ x⁻¹` and the inverse weight mean) are copied, the first in a form for
arbitrary measurable `[0, ∞]`-valued functions.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.MollifiedEnds

/-- **Jensen's inequality for `x ↦ x⁻¹`** on a probability measure, for `[0, ∞]`-valued functions. -/
theorem inv_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) : (∫⁻ x, f x ∂μ)⁻¹ ≤ ∫⁻ x, (f x)⁻¹ ∂μ := by
  by_cases h0 : μ {x | f x = 0} = 0
  swap
  · have hinf : ∫⁻ x, (f x)⁻¹ ∂μ = ⊤ := by
      refine lintegral_eq_top_of_measure_eq_top_ne_zero hf.inv.aemeasurable ?_
      simpa only [ENNReal.inv_eq_top] using h0
    rw [hinf]
    exact le_top
  by_cases htop : μ {x | f x = ⊤} = 0
  swap
  · rw [lintegral_eq_top_of_measure_eq_top_ne_zero hf.aemeasurable htop, ENNReal.inv_top]
    exact zero_le
  have hae : ∀ᵐ x ∂μ, f x ≠ 0 ∧ f x ≠ ⊤ := by
    have h1 : ∀ᵐ x ∂μ, f x ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using h0
    have h2 : ∀ᵐ x ∂μ, f x ≠ ⊤ := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using htop
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have h := ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hf.inv.aemeasurable
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) (μ := μ)
  simp only [Pi.inv_apply] at h
  have hone : ∫⁻ x, f x ^ (1 / 2 : ℝ) * (f x)⁻¹ ^ (1 / 2 : ℝ) ∂μ = 1 := by
    rw [lintegral_congr_ae (g := fun _ => (1 : ℝ≥0∞)) (hae.mono fun x hx => ?_), lintegral_one,
      measure_univ]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_inv_cancel hx.1 hx.2, ENNReal.one_rpow]
  rw [hone] at h
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at h'
  have ha : ∫⁻ x, f x ∂μ ≠ 0 := fun ha => by simp [ha] at h'
  have hb : ∫⁻ x, (f x)⁻¹ ∂μ ≠ 0 := fun hb => by simp [hb] at h'
  exact (ENNReal.inv_le_iff_le_mul (a := ∫⁻ x, f x ∂μ) (b := ∫⁻ x, (f x)⁻¹ ∂μ)
    (fun _ => ha) (fun _ => hb)).2 h'

/-- **The inverse weight mean** `E[𝒲_J(X)⁻¹] = e^{w(0)|J|}` (copied from the private
`KPZ.Foundations.inverse_weight_mean`, `Proofs/Foundations/TwoEnded.lean`). -/
theorem inverse_weight_mean (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {I : Set ℝ} (hI : MeasurableSet I) (hIf : volume I < ⊤) (X : Path) :
    (∫⁻ ω, (ENNReal.ofReal (weight η d v ξ I X ω))⁻¹ ∂P) =
        ENNReal.ofReal (Real.exp (pairPotential η d v 0 * (volume I).toReal)) := by
  let f := pathProfile η d v l I X
  let c := pairPotential η d v 0 * (volume I).toReal
  have hh : ‖f‖ ^ 2 = c := by
    rw [← real_inner_self_eq_norm_sq, Foundations.Profile.inner_profile η hd hv
      ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hI hIf hI hIf]
    simp only [inter_self, sub_self, setIntegral_const, smul_eq_mul, measureReal_def,
      periodize_pairPotential_zero η v hd hdl, c, mul_comm]
  have hi : Integrable (fun ω => Real.exp ((-1 : ℝ) * ξ f ω)) P :=
    (hξ.hasLaw_eval f).integrable_comp (integrable_exp_mul_gaussianReal (-1))
  have hm : (∫ ω, Real.exp ((-1 : ℝ) * ξ f ω) ∂P) = Real.exp (c / 2) := by
    change mgf (ξ f) P (-1) = _
    rw [mgf_gaussianReal (hξ.hasLaw_eval f), Real.coe_toNNReal _ (sq_nonneg _), hh]
    congr 1
    ring
  have he (ω : Ω) : (ENNReal.ofReal (weight η d v ξ I X ω))⁻¹ =
      ENNReal.ofReal (Real.exp (c / 2) * Real.exp ((-1 : ℝ) * ξ f ω)) := by
    rw [weight, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← Real.exp_add]
    congr 2
    dsimp only [f, c]
    ring
  simp_rw [he]
  have hi' := hi.const_mul (Real.exp (c / 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_const_mul, hm, ← Real.exp_add, add_halves]

variable {η : Mollifier} {V' d v : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {μ : Measure (Plane × Plane)}
  [IsProbabilityMeasure μ]

/-- **The ratio of a removal at an end** has mean one and inverse mean at most
`exp(w(0) |I ∩ R ∩ [s,t]|)`; `R` is any measurable set of times. -/
theorem end_ratio_moments (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I R : Set ℝ}
    (hI : MeasurableSet I) (hR : MeasurableSet R) {s t : ℝ} (hst : s < t) :
    (∫⁻ ω, mass η d v ξ I s t (Kernel.const Ω μ) ω /
        mass η d v ξ (I \ R) s t (Kernel.const Ω μ) ω ∂P) = 1 ∧
    (∫⁻ ω, (mass η d v ξ I s t (Kernel.const Ω μ) ω /
        mass η d v ξ (I \ R) s t (Kernel.const Ω μ) ω)⁻¹ ∂P) ≤
      ENNReal.ofReal (Real.exp (pairPotential η d v 0 * (volume ((I ∩ R) ∩ Icc s t)).toReal)) := by
  have hd := hW.d_pos
  have hv := hW.v_pos
  have hwn := hξ.toIsWhiteNoise
  have hH : noiseSigma ξ (Rᶜ ×ˢ univ) ≤ mΩ := Foundations.Regional.noiseSigma_le hwn
  have hC : noiseSigma ξ (R ×ˢ univ) ≤ mΩ := Foundations.Regional.noiseSigma_le hwn
  have hInd : Indep (noiseSigma ξ (Rᶜ ×ˢ univ)) (noiseSigma ξ (R ×ˢ univ)) P :=
    indep_noiseSigma_compl hwn R
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω μ
  have hνH : Measurable[noiseSigma ξ (Rᶜ ×ˢ univ)] (fun ω => ν ω) := by
    simp only [ν, Kernel.const_apply]
    exact measurable_const
  obtain ⟨K, hMark, hKm, hKeq⟩ := Removal.ratio_revealed_kernel hξ η hd hv.le le_top hst hI hR ν
    hH hνH le_rfl (G := 1) measurable_const
  have hpm {J : Set ℝ} (hJ : MeasurableSet J) :
      ∀ᵐ ω ∂P, pathMass η d v ξ J s t ν 1 ω ≠ 0 ∧ pathMass η d v ξ J s t ν 1 ω ≠ ⊤ := by
    filter_upwards [RemovalChain.ae_mass_ne_top (μ := μ) (η := η) hW hξ hJ hst] with ω hω
    rw [← mass_eq_pathMass]
    exact ⟨(RemovalChain.mass_pos (μ := μ) (η := η) hW hξ hJ hst ω).ne', hω⟩
  obtain ⟨W, hWC, hWfix, hWae⟩ := Removal.slab_version hξ η hd hv.le le_top hst (hI.inter hR)
    (R := R) (fun _ hx => hx.1.2) ν
  have hW := Removal.ratio_regional_measurable hC hWC
  have hWae' : ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
      W (X, ω) = ENNReal.ofReal (weight η d v ξ ((I ∩ (R \ ∅)) ∩ Icc s t) X ω) := by
    simpa only [sdiff_empty] using hWae
  have htrans := Removal.ratio_transition hξ η hd hv.le le_top hst hI hR MeasurableSet.empty
    (empty_subset _) ν (G := 1) measurable_const hW hWae' (hpm (hI.diff hR))
    (by simpa only [sdiff_empty] using hpm hI)
  have hratio : ∀ᵐ ω ∂P, mass η d v ξ I s t ν ω / mass η d v ξ (I \ R) s t ν ω =
      ∫⁻ X, W (X, ω) ∂K ω := by
    filter_upwards [htrans, hKeq] with ω ht hKω
    obtain ⟨h1, -⟩ := ht
    simp only [sdiff_empty] at h1
    rw [hKω, h1, mass_eq_pathMass, mass_eq_pathMass]
  have := hMark
  -- the fresh copy of the noise during `R`
  have hQ : Measurable[(noiseSigma ξ (Rᶜ ×ˢ univ)).prod (noiseSigma ξ (R ×ˢ univ))]
      (fun p : Ω × Ω => ∫⁻ X, W (X, p.2) ∂K p.1) := by
    let H := noiseSigma ξ (Rᶜ ×ˢ univ)
    let C := noiseSigma ξ (R ×ˢ univ)
    let _ : MeasurableSpace (Ω × Ω) := H.prod C
    let L : Kernel[H.prod C] (Ω × Ω) Path :=
      (@Removal.kernelOn Ω Path mΩ _ H K hKm).comap Prod.fst measurable_fst
    let w (p : (Ω × Ω) × Path) := W (p.2, p.1.2)
    have hw : Measurable[(H.prod C).prod inferInstance] w :=
      hWC.comp (measurable_snd.prodMk measurable_fst.snd)
    have hQ' : Measurable[H.prod C] (fun p => ∫⁻ X, w (p, X) ∂L p) :=
      hw.lintegral_kernel_prod_right'
    exact hQ'
  have hdiag {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
      (∫⁻ ω, F (∫⁻ X, W (X, ω) ∂K ω) ∂P) = ∫⁻ ω, ∫⁻ ω', F (∫⁻ X, W (X, ω') ∂K ω) ∂P ∂P := by
    have h := lintegral_diagonal_of_indep hH hC hInd (hF.comp hQ) (A := univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ, Function.comp_apply] using h
  have hJ : MeasurableSet ((I ∩ R) ∩ Icc s t) := (hI.inter hR).inter measurableSet_Icc
  have hJf : volume ((I ∩ R) ∩ Icc s t) < ⊤ :=
    ((Metric.isBounded_Icc s t).subset inter_subset_right).measure_lt_top
  have hWsw : Measurable (fun p : Ω × Path => W (p.2, p.1)) := hW.comp measurable_swap
  refine ⟨?_, ?_⟩
  · rw [lintegral_congr_ae hratio]
    have h := hdiag (F := id) measurable_id
    simp only [id] at h
    rw [h]
    have hone (ω : Ω) : (∫⁻ ω', ∫⁻ X, W (X, ω') ∂K ω ∂P) = 1 := by
      rw [lintegral_lintegral_swap (f := fun ω' X => W (X, ω')) hWsw.aemeasurable]
      simp only [Removal.ratio_freshMean hwn η hd hv.le le_top hJ hJf hWfix, lintegral_const,
        measure_univ, mul_one]
    simp only [hone, lintegral_const, measure_univ, mul_one]
  · rw [lintegral_congr_ae (hratio.mono fun ω hω => congrArg Inv.inv hω)]
    rw [hdiag (F := Inv.inv) measurable_inv]
    have hinv (ω : Ω) : (∫⁻ ω', (∫⁻ X, W (X, ω') ∂K ω)⁻¹ ∂P) ≤
        ENNReal.ofReal (Real.exp (pairPotential η d v 0 *
          (volume ((I ∩ R) ∩ Icc s t)).toReal)) := by
      calc (∫⁻ ω', (∫⁻ X, W (X, ω') ∂K ω)⁻¹ ∂P)
          ≤ ∫⁻ ω', ∫⁻ X, (W (X, ω'))⁻¹ ∂K ω ∂P :=
            lintegral_mono fun ω' => inv_lintegral_le (K ω)
              (hW.comp (measurable_id.prodMk measurable_const))
        _ = ∫⁻ X, ∫⁻ ω', (W (X, ω'))⁻¹ ∂P ∂K ω :=
            lintegral_lintegral_swap (f := fun ω' X => (W (X, ω'))⁻¹) hWsw.inv.aemeasurable
        _ = ∫⁻ X, ENNReal.ofReal (Real.exp (pairPotential η d v 0 *
              (volume ((I ∩ R) ∩ Icc s t)).toReal)) ∂K ω := by
            refine lintegral_congr fun X => ?_
            rw [lintegral_congr_ae ((hWfix X).mono fun ω' hω' => congrArg Inv.inv hω')]
            exact inverse_weight_mean η hwn hd hv.le le_top hJ hJf X
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    calc _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (pairPotential η d v 0 *
          (volume ((I ∩ R) ∩ Icc s t)).toReal)) ∂P := lintegral_mono hinv
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **A removal at an end** changes the gain by at most `p (1 + e^K)` in `L^p`, if
`w(0) |I ∩ R ∩ [s,t]| ≤ K`. -/
theorem end_step (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I R : Set ℝ}
    (hI : MeasurableSet I) (hR : MeasurableSet R) {s t : ℝ} (hst : s < t) {K : ℝ}
    (hK : pairPotential η d v 0 * (volume ((I ∩ R) ∩ Icc s t)).toReal ≤ K) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ R) s t μ ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (p * (1 + Real.exp K)) := by
  have hp0 : 0 < p := by linarith
  have hI' : MeasurableSet (I \ R) := hI.diff hR
  obtain ⟨hmean, hinv⟩ := end_ratio_moments (μ := μ) (η := η) hW hξ hI hR hst
  have hae := RemovalChain.ae_gain_sub (μ := μ) (η := η) hW hξ hI hI' hst
  set Ξ : Ω → ℝ≥0∞ := fun ω => mass η d v ξ I s t (Kernel.const Ω μ) ω /
    mass η d v ξ (I \ R) s t (Kernel.const Ω μ) ω with hΞ
  have hΞm : Measurable Ξ :=
    (RemovalChain.measurable_mass hW hξ hI hst).div (RemovalChain.measurable_mass hW hξ hI' hst)
  have hfm : AEStronglyMeasurable (fun ω => gainOf η d v ξ I s t μ ω -
      gainOf η d v ξ (I \ R) s t μ ω) P :=
    ((RemovalChain.measurable_gainOf hW hξ hI hst).sub
      (RemovalChain.measurable_gainOf hW hξ hI' hst)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hp0.le]
  have hE : 0 < Real.exp K := Real.exp_pos K
  have hinvK : (∫⁻ ω, Ξ ω ^ (-1 : ℝ) ∂P) ≤ ENNReal.ofReal (Real.exp K) := by
    simp_rw [ENNReal.rpow_neg_one]
    exact hinv.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hK))
  have hint : ∫⁻ ω, ‖gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ R) s t μ ω‖ₑ ^ p
      ∂P ≤ ENNReal.ofReal (p ^ p * (1 + Real.exp K)) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (p ^ p) * (Ξ ω + Ξ ω ^ (-1 : ℝ)) ∂P := by
          refine lintegral_mono_ae (hae.mono fun ω ⟨h0, htop, heq⟩ => ?_)
          rw [heq, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
            hp0.le]
          have hz : 0 < (Ξ ω).toReal := ENNReal.toReal_pos h0.ne' htop
          refine (ENNReal.ofReal_le_ofReal (RemovalChain.abs_log_rpow_le hz hp)).trans
            (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hz.le (by positivity),
            ENNReal.ofReal_inv_of_pos hz, ENNReal.ofReal_toReal htop, ENNReal.rpow_neg_one]
      _ = ENNReal.ofReal (p ^ p) * (∫⁻ ω, Ξ ω ∂P + ∫⁻ ω, Ξ ω ^ (-1 : ℝ) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hΞm]
      _ ≤ ENNReal.ofReal (p ^ p) * (1 + ENNReal.ofReal (Real.exp K)) := by
          rw [hmean]; gcongr
      _ = ENNReal.ofReal (p ^ p * (1 + Real.exp K)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hE.le,
            ENNReal.ofReal_one]
  calc _ ≤ ENNReal.ofReal (p ^ p * (1 + Real.exp K)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal ((p ^ p * (1 + Real.exp K)) ^ (1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
    _ ≤ ENNReal.ofReal (p * (1 + Real.exp K)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
        gcongr
        calc (1 + Real.exp K) ^ (1 / p) ≤ (1 + Real.exp K) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith)
                (by rw [div_le_one hp0]; exact hp)
          _ = 1 + Real.exp K := Real.rpow_one _

end KPZ.SHF.MollifiedEnds
