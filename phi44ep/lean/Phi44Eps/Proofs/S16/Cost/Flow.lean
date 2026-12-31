module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S16.Cost.Duhamel
import Phi44Eps.Proofs.S16.Cost.Forms
import Phi44Eps.Proofs.S16.Cost.Gronwall
import Phi44Eps.Proofs.S16.Cost.Measurable
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Laws.Tower
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The gradient of a mean at a coarse length

Paper `paper/phi44eps.tex`, Proposition 16.8(ii), lines 6515–6530: `|K_r^{1/2}∂E_{R,h}[F]| ≤ Π_{r,R} E_{R,h}[|K_r^{1/2}∂E_{r,h_r}[F]|]` for `2s₀ ≤ r ≤ R` (`abs_smooth_meanGrad_le`). The means `X_t` of
`|K_r^{1/2}∂E_{t,h_t}[F]|` over `h_t` satisfy `X_s ≤ X_r + ∫_r^s α d_t K_tG_t X_t dt/t`: this is `enorm_smooth_meanGrad_le`, integrated over the law of `h_s` (`mean_le`). They are bounded by the variance of `F`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.CostBounds

variable {M : ObsModel}

/-- The laws of `h_a` under `E_{s,k}` are a Markov kernel, and the law under `E_{R,h}` is their mixture. -/
private theorem exists_obsKernel (hM : M.IsAdmissible) {a s : ℝ} (ha : 0 < a) (has : a ≤ s) :
    ∃ κ : Kernel M.Fld M.Fld, IsMarkovKernel κ ∧ (∀ k, κ k = M.obsLaw a (.ofReal s) k) ∧
      ∀ (R : ℝ≥0∞) (h : M.Fld), IsChainBase R h → .ofReal s ≤ R → M.obsLaw a R h = κ ∘ₘ M.obsLaw s R h := by
  obtain ⟨κ, hκ, e⟩ := ObsLaws.exists_pairKernel (N := M.N) (ε := M.ε) (lam := M.lam) hM.param.1 a (ha.trans_le has)
  refine ⟨κ.map Prod.snd, Kernel.IsMarkovKernel.map _ measurable_snd, fun k => ?_, fun R h hb hR => ?_⟩
  · rw [Kernel.map_apply _ measurable_snd, e]
    rfl
  · have h1 := ((observationTower M hM R h hb a ha ((ENNReal.ofReal_le_ofReal has).trans hR)).2.2.2.1 s has hR).2
    have h2 : (fun k => M.pairLaw a (.ofReal s) k) = κ := (funext e).symm
    rw [h2] at h1
    change (M.pairLaw a R h).map Prod.snd = _
    rw [h1]
    exact Measure.map_comp _ _ measurable_snd

private theorem measurable_smooth_meanGrad (r t : ℝ) (F : M.Fld → ℝ) (y : TorusSite M.N) : Measurable fun q => (M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun z _ => (measurable_fderiv_apply_const ℝ (fun k => ∫ η, F η ∂M.etaLaw (.ofReal t) k) (Pi.single z 1)).const_mul (M.smooth r y z)

variable {r R : ℝ} {h : M.Fld} {F : M.Fld → ℝ} {V : M.Fld → M.Fld}

/-- The mean of `|K_r^{1/2}∂E_{t,h_t}[F]|(y)` is measurable in `t`. -/
private theorem exists_measurable_version (hM : M.IsAdmissible) (hr : M.s₀ < r) (hFm : Measurable F) (y : TorusSite M.N) :
    ∃ Ψ : ℝ × M.Fld → ℝ≥0∞, Measurable Ψ ∧ ∀ (t s : ℝ) (k : M.Fld), r ≤ t → t ≤ s → M.HasGradient (.ofReal s) k F V →
      ∫⁻ q, Ψ (t, q) ∂M.obsLaw t (.ofReal s) k = ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y‖ₑ ∂M.obsLaw t (.ofReal s) k := by
  obtain ⟨g, hg, e⟩ := exists_measurable_meanGrad hM hFm
  refine ⟨fun p => ‖(M.smooth r *ᵥ g p) y‖ₑ, ?_, fun t s k hrt hts hk => lintegral_congr_ae ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun z _ => ((measurable_pi_apply z).comp hg).const_mul (M.smooth r y z)).enorm
  · have ht := hr.trans_le hrt
    have hb := MeanDeriv.isBase_ofReal hM (ht.trans_le hts) k
    filter_upwards [(ObsResponse.energy_freezing hM hb ht (ENNReal.ofReal_le_ofReal hts) hk).1] with q hq
    simp only [e t ht q (CostDual.memLp_of_hasGradient hM (MeanDeriv.isBase_ofReal hM ht q) hq)]

/-- **The integral inequality for the means.** -/
private theorem mean_le (hM : M.IsAdmissible) (hr : M.s₀ < r) (hFm : Measurable F) (hF : M.HasGradient (.ofReal R) h F V) {s : ℝ} (hrs : r ≤ s) (hsR : s ≤ R) (x : TorusSite M.N) :
    ∫⁻ k, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal s) F k) x‖ₑ ∂M.obsLaw s (.ofReal R) h ≤
      ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) x‖ₑ ∂M.obsLaw r (.ofReal R) h +
      ∫⁻ t in Set.Icc r s, ∑ y, .ofReal (chainResponse M.N M.ε M.g M.lam t 0 x y / t) * ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y‖ₑ ∂M.obsLaw t (.ofReal R) h := by
  have hr0 := hM.s₀_pos.trans hr
  have hb := MeanDeriv.isBase_ofReal hM (hr.trans_le (hrs.trans hsR)) h
  have hsR' := ENNReal.ofReal_le_ofReal hsR
  have hP := ObsVariance.isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hfr := (ObsResponse.energy_freezing hM hb (hr.trans_le hrs) hsR' hF).1
  choose Ψ hΨ eΨ using fun y => exists_measurable_version (V := V) hM hr hFm y
  choose Φ hΦ eΦ using fun y => exists_measurable_mean hM s (hΨ y)
  let c : TorusSite M.N → ℝ → ℝ≥0∞ := fun y t => .ofReal (chainResponse M.N M.ε M.g M.lam (max r t) 0 x y / max r t)
  have hc (y : TorusSite M.N) : Measurable (c y) := (continuous_rate hM.ε_nonneg hM.ε_le hM.param hr0 x y).measurable.ennreal_ofReal
  have ec {t : ℝ} (ht : r ≤ t) (y : TorusSite M.N) : c y t = .ofReal (chainResponse M.N M.ε M.g M.lam t 0 x y / t) := by simp only [c, max_eq_right ht]
  -- the mixture over `h_s`
  have tower {t : ℝ} (ht : 0 < t) (hts : t ≤ s) {f : M.Fld → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ k, ∫⁻ q, f q ∂M.obsLaw t (.ofReal s) k ∂M.obsLaw s (.ofReal R) h = ∫⁻ q, f q ∂M.obsLaw t (.ofReal R) h := by
    obtain ⟨κ, -, e1, e2⟩ := exists_obsKernel hM ht hts
    rw [e2 _ h hb.chain hsR', Measure.lintegral_bind κ.measurable.aemeasurable hf.aemeasurable]
    simp only [e1]
  have hmr := (measurable_smooth_meanGrad r r F x).enorm
  have hm1 : Measurable fun k => ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) x‖ₑ ∂M.obsLaw r (.ofReal s) k := by
    obtain ⟨κ, -, e1, -⟩ := exists_obsKernel hM hr0 hrs
    simp only [← e1]
    exact hmr.lintegral_kernel
  calc _ ≤ ∫⁻ k, (∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) x‖ₑ ∂M.obsLaw r (.ofReal s) k + ∫⁻ t in Set.Ico r s, ∑ y, c y t * Φ y (t, k)) ∂M.obsLaw s (.ofReal R) h := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfr] with k hk
        refine (enorm_smooth_meanGrad_le hM hr hrs hk x).trans_eq ?_
        rw [setLIntegral_congr Ico_ae_eq_Icc.symm]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ico fun t ht => Finset.sum_congr rfl fun y _ => ?_
        rw [ec ht.1, eΦ y t (hr.le.trans ht.1) ht.2 k, eΨ y t s k ht.1 ht.2.le hk]
    _ = ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) x‖ₑ ∂M.obsLaw r (.ofReal R) h + ∫⁻ t in Set.Ico r s, ∫⁻ k, ∑ y, c y t * Φ y (t, k) ∂M.obsLaw s (.ofReal R) h := by
        rw [lintegral_add_left hm1, tower hr0 hrs hmr, lintegral_lintegral_swap]
        exact (Finset.measurable_sum _ fun y _ => ((hc y).comp measurable_snd).mul ((hΦ y).comp measurable_swap)).aemeasurable
    _ = _ := by
        rw [setLIntegral_congr (Ico_ae_eq_Icc (a := r) (b := s)).symm]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
        have hΦt (y : TorusSite M.N) : Measurable fun k => Φ y (t, k) := (hΦ y).comp measurable_prodMk_left
        rw [lintegral_finsetSum _ fun y _ => (hΦt y).const_mul _]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hΨt : Measurable fun q => Ψ y (t, q) := (hΨ y).comp measurable_prodMk_left
        rw [lintegral_const_mul _ (hΦt y), ec ht.1, ← eΨ y t R h ht.1 (ht.2.le.trans hsR) hF, ← tower (hr0.trans_le ht.1) ht.2.le hΨt]
        congr 1
        exact lintegral_congr fun k => eΦ y t (hr.le.trans ht.1) ht.2 k

/-- The means are bounded by the variance of `F`. -/
private theorem mean_lt (hM : M.IsAdmissible) (hr : 2 * M.s₀ ≤ r) (hF : M.HasGradient (.ofReal R) h F V) {B : ℝ} (hB : ∀ t ∈ Set.Icc r R, M.chi (.ofReal t) ≤ B) {t : ℝ} (ht : t ∈ Set.Icc r R)
    (y : TorusSite M.N) :
    ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y‖ₑ ∂M.obsLaw t (.ofReal R) h ≤ .ofReal (1 + (2 * M.θ⁻¹ + B) * Var[fun p => F p.2; M.fieldEtaLaw (.ofReal R) h]) := by
  have hr1 : M.s₀ < r := by linarith [hM.s₀_pos]
  have ht1 := hr1.trans_le ht.1
  have hb := MeanDeriv.isBase_ofReal hM (ht1.trans_le ht.2) h
  have hR := ENNReal.ofReal_le_ofReal ht.2
  have hP := ObsVariance.isProbabilityMeasure_obsLaw hM t (.ofReal R) h
  have hF3 := MeanDeriv.memLp_comp_snd (CostDual.memLp_of_hasGradient hM hb hF)
  obtain ⟨h1, h2⟩ := ObsVariance.variance_eq hM hb.chain ht1.le hR hF3
  have hθ := inv_pos.2 (ObsLaws.θ_pos hM)
  have hB0 : 0 ≤ 2 * M.θ⁻¹ + B := by linarith [hB t ht, SmoothGrad.chi_nonneg hM (hM.s₀_pos.trans ht1)]
  have h3 : Integrable (fun q => 1 + (2 * M.θ⁻¹ + B) * Var[fun p => F p.2; M.fieldEtaLaw (.ofReal t) q]) (M.obsLaw t (.ofReal R) h) := (integrable_const _).add (h1.const_mul _)
  calc _ ≤ ∫⁻ q, .ofReal (1 + (2 * M.θ⁻¹ + B) * Var[fun p => F p.2; M.fieldEtaLaw (.ofReal t) q]) ∂M.obsLaw t (.ofReal R) h := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ObsResponse.energy_freezing hM hb ht1 hR hF).1] with q hq
        have h4 := CostDual.memLp_of_hasGradient hM (MeanDeriv.isBase_ofReal hM ht1 q) hq
        have h5 := sqNorm_smooth_meanGradPair_le hM hr ht.1 q (MeanDeriv.memLp_comp_snd h4)
        rw [((meanDerivative M hM t q ht1).2.1 F h4).2.2.1] at h5
        have h6 : (M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y ^ 2 ≤ sqNorm (M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) :=
          Finset.single_le_sum (f := fun y => (M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
        have h7 := mul_le_mul_of_nonneg_right (add_le_add_right (hB t ht) (2 * M.θ⁻¹)) (variance_nonneg (fun p : M.Fld × M.Fld => F p.2) (M.fieldEtaLaw (.ofReal t) q))
        rw [Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_abs ((M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y), sq_nonneg (|(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y| - 1)]
    _ = .ofReal (∫ q, (1 + (2 * M.θ⁻¹ + B) * Var[fun p => F p.2; M.fieldEtaLaw (.ofReal t) q]) ∂M.obsLaw t (.ofReal R) h) :=
        (ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun q => add_nonneg zero_le_one (mul_nonneg hB0 (variance_nonneg _ _)))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const _) (h1.const_mul _), integral_const_mul, h2]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        have h8 := ObsVariance.meanVar_nonneg (M := M) (R := .ofReal R) (h := h) (t := t) fun p : M.Fld × M.Fld => F p.2
        exact add_le_add_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h8) hB0) 1

/-- The bound for a measurable `F`. -/
private theorem abs_smooth_meanGrad_le_of_measurable (hM : M.IsAdmissible) (hr : 2 * M.s₀ ≤ r) (hrR : r ≤ R) (hFm : Measurable F) (hF : M.HasGradient (.ofReal R) h F V) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc r R, M.chi (.ofReal t) ≤ B) :
    (∀ y, Integrable (fun q => |(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) y|) (M.obsLaw r (.ofReal R) h)) ∧
    ∀ x, |(M.smooth r *ᵥ M.meanGrad (.ofReal R) F h) x| ≤
      (chainPropagator M.N M.ε M.g M.lam r R *ᵥ fun y => ∫ q, |(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) y| ∂M.obsLaw r (.ofReal R) h) x := by
  have h0 := hM.s₀_pos
  have hr1 : M.s₀ < r := by linarith
  have hr0 := h0.trans hr1
  set Y : ℝ → TorusSite M.N → ℝ≥0∞ := fun t y => ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y‖ₑ ∂M.obsLaw t (.ofReal R) h with hY
  set B' : ℝ := 1 + (2 * M.θ⁻¹ + B) * Var[fun p => F p.2; M.fieldEtaLaw (.ofReal R) h] with hB'
  have hYB {t : ℝ} (ht : t ∈ Set.Icc r R) (y : TorusSite M.N) : Y t y ≤ .ofReal B' := mean_lt hM hr hF hB ht y
  have hYt {t : ℝ} (ht : t ∈ Set.Icc r R) (y : TorusSite M.N) : Y t y ≠ ⊤ := ((hYB ht y).trans_lt ENNReal.ofReal_lt_top).ne
  have hbd (t : ℝ) (ht : t ∈ Set.Icc r R) (y : TorusSite M.N) : |(Y t y).toReal| ≤ max B' 0 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hYB ht y)).trans_eq ?_
    rw [ENNReal.toReal_ofReal']
  have hm (y : TorusSite M.N) : AEStronglyMeasurable (fun t => (Y t y).toReal) (volume.restrict (Set.Icc r R)) := by
    obtain ⟨Ψ, hΨ, eΨ⟩ := exists_measurable_version (V := V) hM hr1 hFm y
    obtain ⟨Φ, hΦ, eΦ⟩ := exists_measurable_mean hM R hΨ
    have h1 : Measurable fun t => (Φ (t, h)).toReal := (hΦ.comp (measurable_id.prodMk measurable_const)).ennreal_toReal
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
    refine h1.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun t ht => ?_))
    simp only [hY]
    rw [eΦ t (hr1.le.trans ht.1) ht.2 h, eΨ t R h ht.1 ht.2.le hF]
  have key := le_chainPropagator (N := M.N) hM.ε_nonneg hM.ε_le hM.param hr0 hrR hm hbd fun s hs x => ?_
  · have h2 (y : TorusSite M.N) : (Y r y).toReal = ∫ q, |(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) y| ∂M.obsLaw r (.ofReal R) h :=
      (integral_norm_eq_lintegral_enorm (measurable_smooth_meanGrad r r F y).aestronglyMeasurable).symm
    have h3 (x : TorusSite M.N) : (Y R x).toReal = |(M.smooth r *ᵥ M.meanGrad (.ofReal R) F h) x| := by
      simp only [hY]
      rw [show M.obsLaw R (.ofReal R) h = Measure.dirac h from ObsLaws.obsLaw_self hM.param.1 (hr0.trans_le hrR) h, lintegral_dirac, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    refine ⟨fun y => ⟨(measurable_smooth_meanGrad r r F y).aestronglyMeasurable.norm, ?_⟩, fun x => ?_⟩
    · change ∫⁻ q, ‖|(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) y|‖ₑ ∂M.obsLaw r (.ofReal R) h < ⊤
      simp only [Real.enorm_abs]
      exact (hYt ⟨le_rfl, hrR⟩ y).lt_top
    · rw [← h3 x, ← funext h2]
      exact key x
  · have hc {t : ℝ} (ht : t ∈ Set.Icc r s) (y : TorusSite M.N) : 0 ≤ chainResponse M.N M.ε M.g M.lam t 0 x y / t :=
      div_nonneg (SourceTangent.response_nonneg hM.ε_nonneg hM.ε_le hM.param (hr0.trans_le ht.1) 0 x y) (hr0.trans_le ht.1).le
    have hi : IntegrableOn (fun t => ∑ y, chainResponse M.N M.ε M.g M.lam t 0 x y / t * (Y t y).toReal) (Set.Icc r s) := by
      refine integrable_finsetSum _ fun y _ => ?_
      have h1 : IntegrableOn (fun t => (Y t y).toReal) (Set.Icc r s) :=
        IntegrableOn.mono_set (.of_bound (by simp) (hm y) _ ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht => hbd t ht y))) (Set.Icc_subset_Icc_right hs.2)
      refine h1.continuousOn_mul (((continuous_rate hM.ε_nonneg hM.ε_le hM.param hr0 x y).continuousOn).congr fun t ht => ?_) isCompact_Icc
      simp only [max_eq_right ht.1]
    have h0' : 0 ≤ ∫ t in Set.Icc r s, ∑ y, chainResponse M.N M.ε M.g M.lam t 0 x y / t * (Y t y).toReal :=
      setIntegral_nonneg measurableSet_Icc fun t ht => Finset.sum_nonneg fun y _ => mul_nonneg (hc ht y) ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg h0'), ENNReal.ofReal_add ENNReal.toReal_nonneg h0', ENNReal.ofReal_toReal (hYt hs x), ENNReal.ofReal_toReal (hYt ⟨le_rfl, hrR⟩ x),
      ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht => Finset.sum_nonneg fun y _ => mul_nonneg (hc ht y) ENNReal.toReal_nonneg))]
    refine (mean_le hM hr1 hFm hF hs.1 hs.2 x).trans_eq ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hc ht y) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_mul (hc ht y), ENNReal.ofReal_toReal (hYt ⟨ht.1, ht.2.trans hs.2⟩ y)]

/-- **The gradient of a mean at a coarse length**: `|K_r^{1/2}∂E_{R,h}[F]| ≤ Π_{r,R} E_{R,h}[|K_r^{1/2}∂E_{r,h_r}[F]|]`. -/
theorem abs_smooth_meanGrad_le (hM : M.IsAdmissible) (hr : 2 * M.s₀ ≤ r) (hrR : r ≤ R) (hF : M.HasGradient (.ofReal R) h F V) {B : ℝ} (hB : ∀ t ∈ Set.Icc r R, M.chi (.ofReal t) ≤ B) :
    (∀ y, Integrable (fun q => |(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) y|) (M.obsLaw r (.ofReal R) h)) ∧
    ∀ x, |(M.smooth r *ᵥ M.meanGrad (.ofReal R) F h) x| ≤
      (chainPropagator M.N M.ε M.g M.lam r R *ᵥ fun y => ∫ q, |(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) y| ∂M.obsLaw r (.ofReal R) h) x := by
  have hr1 : M.s₀ < r := by linarith [hM.s₀_pos]
  have hb := MeanDeriv.isBase_ofReal hM (hr1.trans_le hrR) h
  have h1 := (CostDual.memLp_of_hasGradient hM hb hF).aestronglyMeasurable.aemeasurable
  have e {t : ℝ} (ht : M.s₀ < t) (q : M.Fld) : M.meanGrad (.ofReal t) F q = M.meanGrad (.ofReal t) (h1.mk F) q := by
    have h2 : (fun k => ∫ η, F η ∂M.etaLaw (.ofReal t) k) = fun k => ∫ η, h1.mk F η ∂M.etaLaw (.ofReal t) k :=
      funext fun k => integral_congr_ae ((ObsResponse.etaLaw_ac hM (MeanDeriv.isBase_ofReal hM ht k) hb).ae_eq h1.ae_eq_mk)
    simp only [ObsModel.meanGrad, h2]
  have hF' : M.HasGradient (.ofReal R) h (h1.mk F) V := by
    obtain ⟨f, W, a1, a2, a3⟩ := hF
    exact ⟨f, W, a1.trans h1.ae_eq_mk, a2, a3⟩
  simp only [e hr1, e (hr1.trans_le hrR)]
  exact abs_smooth_meanGrad_le_of_measurable hM hr hrR h1.measurable_mk hF' hB

end Phi44Eps.Proofs.CostBounds
