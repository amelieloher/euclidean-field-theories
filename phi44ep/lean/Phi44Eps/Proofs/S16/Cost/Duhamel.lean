module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Main
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The gradient of a mean along the lengths

Paper `paper/phi44eps.tex`, Proposition 16.8(ii), lines 6515–6530. For `s₀ < r ≤ s` and `F` in the form domain of `(s,k)`, with `g_t(q) = ∂E_{t,q}[F]`, the covariance formula of line 6480 for `F` and `⟨a,φ⟩` gives
`⟨a,g_s(k)⟩ = E_{s,k}[⟨a,g_r(h_r)⟩] + ∫_r^s α d_t E_{s,k}[⟨G_t(h_t)a, K_t g_t(h_t)⟩] dt/t` (`duhamel`). As `0 ≤ G_t(q) ≤ G_t` and `K_t = e^{(t²-r²/2)Δ}K_r^{1/2}`, the functions `|K_r^{1/2}g_t|` satisfy a linear integral
inequality with the matrix `α d_t K_t G_t` (`enorm_smooth_meanGrad_le`). In the paper this is the bound `𝒥 ≤ Π_{r,R}` for the derivative of the flow; here no path is used.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.CostBounds

open MobilityBounds

variable {M : ObsModel}

private theorem memLp_dot (hM : M.IsAdmissible) (a : M.Fld) (R : ℝ≥0∞) (k : M.Fld) : MemLp (fun p : M.Fld × M.Fld => a ⬝ᵥ p.1) 2 (M.fieldEtaLaw R k) :=
  memLp_finsetSum _ fun x _ => (MeanDeriv.memLp_fst hM R k x).const_mul (a x)

/-- `⟨a,∂E_{s,k}[F]⟩ = cov_{s,k}(⟨a,φ⟩,F) + θ⁻¹E_{s,k}[⟨a,∇F⟩]`. -/
private theorem dot_meanGrad (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) {k : M.Fld} {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient (.ofReal s) k F V) (a : M.Fld) :
    a ⬝ᵥ M.meanGrad (.ofReal s) F k = cov[fun p => F p.2, fun p => a ⬝ᵥ p.1; M.fieldEtaLaw (.ofReal s) k] + ∫ p, M.θ⁻¹ * (a ⬝ᵥ V p.2) ∂M.fieldEtaLaw (.ofReal s) k := by
  have hb := MeanDeriv.isBase_ofReal hM hs k
  have hF2 := CostDual.memLp_of_hasGradient hM hb hF
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal s) k
  have hV (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => V p.2 x) 2 (M.fieldEtaLaw (.ofReal s) k) := MeanDeriv.memLp_comp_snd (TwoScale.memLp_gradient hM hF x)
  have e (x : TorusSite M.N) : ∫ η, V η x ∂M.etaLaw (.ofReal s) k = ∫ p, V p.2 x ∂M.fieldEtaLaw (.ofReal s) k := by
    rw [← MeanDeriv.map_snd_fieldEtaLaw]
    refine integral_map measurable_snd.aemeasurable ?_
    rw [MeanDeriv.map_snd_fieldEtaLaw]
    exact (TwoScale.memLp_gradient hM hF x).aestronglyMeasurable
  have h1 := covariance_fun_sum_right (μ := M.fieldEtaLaw (.ofReal s) k) (X := fun x p => a x * p.1 x) (fun x => (MeanDeriv.memLp_fst hM _ k x).const_mul (a x)) (MeanDeriv.memLp_comp_snd hF2)
  simp only [dotProduct]
  rw [h1, integral_const_mul, integral_finsetSum _ fun x _ => ((hV x).integrable one_le_two).const_mul (a x), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [((meanDerivative M hM s k hs).2.1 F hF2).2.2.2 V hF x, covariance_const_mul_right, integral_const_mul, e, covariance_comm]
  ring

/-- `∂E_{t,q}[⟨a,φ⟩] = G_t(q)a`. -/
private theorem meanGradPair_dot (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) (q a : M.Fld) :
    M.meanGradPair (.ofReal t) (fun p => a ⬝ᵥ p.1) q = M.covAt (.ofReal t) q *ᵥ a := by
  have h0 (x : TorusSite M.N) : MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw (.ofReal t) q) := by
    rw [← MeanDeriv.map_fst_fieldEtaLaw hM]
    refine (memLp_map_measure_iff (continuous_apply x).aestronglyMeasurable measurable_fst.aemeasurable).2 (MeanDeriv.memLp_fst hM _ q x)
  have h1 : MemLp (fun φ : M.Fld => a ⬝ᵥ φ) 2 (M.spinLaw (.ofReal t) q) := memLp_finsetSum _ fun x _ => (h0 x).const_mul (a x)
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal t) q
  funext x
  rw [(meanDerivative M hM t q ht).2.2 _ h1 x]
  simp only [dotProduct, Matrix.mulVec]
  rw [covariance_fun_sum_right (X := fun y φ => a y * φ y) (fun y => (h0 y).const_mul (a y)) (h0 x)]
  exact Finset.sum_congr rfl fun y _ => by rw [covariance_const_mul_right, mul_comm]; rfl

/-- **The gradient of a mean along the lengths.** -/
theorem duhamel (hM : M.IsAdmissible) {r s : ℝ} (hr : M.s₀ < r) (hrs : r ≤ s) {k : M.Fld} {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient (.ofReal s) k F V) (a : M.Fld) :
    a ⬝ᵥ M.meanGrad (.ofReal s) F k = ∫ q, a ⬝ᵥ M.meanGrad (.ofReal r) F q ∂M.obsLaw r (.ofReal s) k +
      ∫ t in Set.Icc r s, M.α * M.d t * (∫ q, (M.smooth t *ᵥ M.meanGrad (.ofReal t) F q) ⬝ᵥ (M.smooth t *ᵥ (M.covAt (.ofReal t) q *ᵥ a)) ∂M.obsLaw t (.ofReal s) k) / t := by
  have hs := hr.trans_le hrs
  have hs0 := hM.s₀_pos.trans hs
  have hb := MeanDeriv.isBase_ofReal hM hs k
  have hR := ENNReal.ofReal_le_ofReal hrs
  have hF2 := CostDual.memLp_of_hasGradient hM hb hF
  have hF3 := MeanDeriv.memLp_comp_snd hF2
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal s) k
  obtain ⟨κ, hκ, eκ, hmix⟩ := ObsVariance.exists_fieldEtaKernel hM hr.le
  have hmix := hmix _ k hb.chain hR
  have hW : Integrable (fun p : M.Fld × M.Fld => M.θ⁻¹ * (a ⬝ᵥ V p.2)) (M.fieldEtaLaw (.ofReal s) k) :=
    ((memLp_finsetSum _ fun x _ => (MeanDeriv.memLp_comp_snd (TwoScale.memLp_gradient hM hF x)).const_mul (a x)).integrable one_le_two).const_mul _
  obtain ⟨h1, -, -, h4⟩ := covarianceAlongObservations M hM _ k hb r hr hR _ _ hF3 (memLp_dot hM a _ k)
  have e1 : coarseLengths r (.ofReal s) = Set.Icc r s := by
    ext t
    simp [coarseLengths, ENNReal.ofReal_le_ofReal_iff hs0.le]
  have hW1 := hW
  rw [hmix] at hW1
  have h5 := ObsVariance.integral_mean hW1
  have h6 := ObsVariance.integrable_mean hW1
  simp only [eκ] at h5 h6
  rw [← hmix] at h5
  rw [dot_meanGrad hM hs hF a, h4, ← h5, e1, add_right_comm, ← integral_add h1 h6]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [(ObsResponse.energy_freezing hM hb hr hR hF).1] with q hq
    exact (dot_meanGrad hM hr hq a).symm
  · refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have ht' := hr.trans_le ht.1
    have h7 := ObsVariance.ae_memLp_fieldEtaLaw hM hb.chain ht'.le (ENNReal.ofReal_le_ofReal ht.2) hF3
    have h8 : (fun q => (M.smooth t *ᵥ M.meanGradPair (.ofReal t) (fun p => F p.2) q) ⬝ᵥ (M.smooth t *ᵥ M.meanGradPair (.ofReal t) (fun p => a ⬝ᵥ p.1) q)) =ᵐ[M.obsLaw t (.ofReal s) k]
        fun q => (M.smooth t *ᵥ M.meanGrad (.ofReal t) F q) ⬝ᵥ (M.smooth t *ᵥ (M.covAt (.ofReal t) q *ᵥ a)) := by
      filter_upwards [(ObsResponse.energy_freezing hM hb ht' (ENNReal.ofReal_le_ofReal ht.2) hF).1] with q hq
      rw [meanGradPair_dot hM ht', ((meanDerivative M hM t q ht').2.1 F (CostDual.memLp_of_hasGradient hM (MeanDeriv.isBase_ofReal hM ht' q) hq)).2.2.1]
    simp only
    rw [integral_congr_ae h8]

/-- `α d_t K_t G_t` as a product of matrices. -/
private theorem chainResponse_eq {t : ℝ} (ht : 0 < t) (x y : TorusSite M.N) :
    chainResponse M.N M.ε M.g M.lam t 0 x y = M.α * M.d t * (heat M.N (t ^ 2) * M.cov (.ofReal t)) x y := by
  have e : M.cov (.ofReal t) = fieldCov (torusCutLaw M.N M.ε M.g M.lam t 0) := by rw [ObsModel.cov, ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal ht]
  rw [e]
  rfl

private theorem cov_symm (R : ℝ≥0∞) : (M.cov R)ᵀ = M.cov R := by
  ext x y
  exact covariance_comm _ _

private theorem heat_symm {t : ℝ} (ht : 0 ≤ t) : (heat M.N t)ᵀ = heat M.N t := by
  simpa using (posSemidef_heat (N := M.N) ht).isHermitian.eq

/-- The integrand of `duhamel` for `a = K_r^{1/2}δ_x`. -/
private theorem abs_integrand_le (hM : M.IsAdmissible) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (q g : M.Fld) (x : TorusSite M.N) :
    |(M.smooth t *ᵥ g) ⬝ᵥ (M.smooth t *ᵥ (M.covAt (.ofReal t) q *ᵥ (M.smooth r *ᵥ Pi.single x 1)))| ≤
      ∑ y, (heat M.N (t ^ 2) * M.cov (.ofReal t)) x y * |(M.smooth r *ᵥ g) y| := by
  have ht := hr.trans_le hrt
  set b : M.Fld := M.smooth r *ᵥ Pi.single x 1 with hb
  have hb0 (y : TorusSite M.N) : 0 ≤ b y := by
    simp only [hb, Matrix.mulVec_single_one, Matrix.col_apply]
    exact SmoothGrad.smooth_nonneg M r _ _
  have hu : 0 ≤ t ^ 2 - r ^ 2 / 2 := by nlinarith
  set H := heat M.N (t ^ 2 - r ^ 2 / 2) with hH
  have hH0 (y z : TorusSite M.N) : 0 ≤ H y z := heat_nonneg hu y z
  set v : M.Fld := fun y => |(M.smooth r *ᵥ g) y| with hv
  have hv0 (y : TorusSite M.N) : 0 ≤ v y := abs_nonneg _
  have e1 : (M.smooth t *ᵥ g) ⬝ᵥ (M.smooth t *ᵥ (M.covAt (.ofReal t) q *ᵥ b)) = (H *ᵥ (M.smooth r *ᵥ g)) ⬝ᵥ (M.covAt (.ofReal t) q *ᵥ b) := by
    have c0 : M.smooth t * M.smooth t = H * M.smooth r := by
      rw [← heat_half, ← heat_half, heat_mul, hH, heat_mul]
      congr 1
      ring
    rw [← SmoothGrad.smooth_dotProduct, Matrix.mulVec_mulVec g, Matrix.mulVec_mulVec g, c0]
  have e2 : (H *ᵥ v) ⬝ᵥ (M.cov (.ofReal t) *ᵥ b) = ∑ y, (heat M.N (t ^ 2) * M.cov (.ofReal t)) x y * v y := by
    have c1 : H * M.cov (.ofReal t) * M.smooth r = heat M.N (t ^ 2) * M.cov (.ofReal t) := by
      rw [Matrix.mul_assoc, ← heat_half, ((isConv_cov M _).commute (isConv_heat (r ^ 2 / 2))).eq, ← Matrix.mul_assoc, hH, heat_mul]
      congr 2
      ring
    have c2 : (heat M.N (t ^ 2) * M.cov (.ofReal t))ᵀ = heat M.N (t ^ 2) * M.cov (.ofReal t) := by
      rw [Matrix.transpose_mul, cov_symm, heat_symm (sq_nonneg t), ((isConv_cov M _).commute (isConv_heat (t ^ 2))).eq]
    have c3 : (H *ᵥ v) ⬝ᵥ (M.cov (.ofReal t) *ᵥ b) = v ⬝ᵥ ((H * M.cov (.ofReal t) * M.smooth r) *ᵥ Pi.single x 1) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, ← Matrix.mulVec_transpose, heat_symm hu]
    rw [c3, c1, Matrix.mulVec_single_one, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.col_apply, mul_comm]
    exact congrArg (· * v y) (congrFun (congrFun c2 x) y)
  rw [e1, ← e2]
  simp only [dotProduct, Matrix.mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (Finset.sum_nonneg fun z _ => mul_nonneg (hH0 y z) (hv0 z))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (hH0 y z)]
    rfl
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    obtain ⟨h1, h2⟩ := SmoothGrad.covAt_bounds hM ht q y z
    rw [abs_mul, abs_of_nonneg h1, abs_of_nonneg (hb0 z)]
    exact mul_le_mul_of_nonneg_right h2 (hb0 z)

/-- **The integral inequality for `|K_r^{1/2}∂E_{t,q}[F]|`**, for one value of the coarse observation. -/
theorem enorm_smooth_meanGrad_le (hM : M.IsAdmissible) {r s : ℝ} (hr : M.s₀ < r) (hrs : r ≤ s) {k : M.Fld} {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient (.ofReal s) k F V)
    (x : TorusSite M.N) :
    ‖(M.smooth r *ᵥ M.meanGrad (.ofReal s) F k) x‖ₑ ≤ ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal r) F q) x‖ₑ ∂M.obsLaw r (.ofReal s) k +
      ∫⁻ t in Set.Icc r s, ∑ y, .ofReal (chainResponse M.N M.ε M.g M.lam t 0 x y / t) * ∫⁻ q, ‖(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y‖ₑ ∂M.obsLaw t (.ofReal s) k := by
  have hr0 := hM.s₀_pos.trans hr
  have e (g : M.Fld) : (M.smooth r *ᵥ Pi.single x 1) ⬝ᵥ g = (M.smooth r *ᵥ g) x := by rw [SmoothGrad.smooth_dotProduct, single_one_dotProduct]
  have h1 := duhamel hM hr hrs hF (M.smooth r *ᵥ Pi.single x 1)
  simp only [e] at h1
  rw [h1]
  refine (enorm_add_le _ _).trans (add_le_add (enorm_integral_le_lintegral_enorm _) ((enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)))
  have ht0 := hr0.trans_le ht.1
  have hα : 0 ≤ M.α * M.d t / t := by
    have h2 : 0 ≤ M.α := by
      change 0 ≤ alphaExp M.ε
      unfold alphaExp
      linarith [hM.ε_nonneg]
    have h3 : 0 ≤ M.d t := (div_pos (Real.rpow_pos_of_pos ht0 _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hM.ε_le]))).le
    positivity
  have hK (y : TorusSite M.N) : 0 ≤ (heat M.N (t ^ 2) * M.cov (.ofReal t)) x y :=
    Finset.sum_nonneg fun z _ => mul_nonneg (heat_nonneg (sq_nonneg t) x z) (SmoothGrad.covAt_bounds hM ht0 0 z y).1
  have h4 (q : M.Fld) : ‖(M.smooth t *ᵥ M.meanGrad (.ofReal t) F q) ⬝ᵥ (M.smooth t *ᵥ (M.covAt (.ofReal t) q *ᵥ (M.smooth r *ᵥ Pi.single x 1)))‖ₑ ≤
      ∑ y, ENNReal.ofReal ((heat M.N (t ^ 2) * M.cov (.ofReal t)) x y) * ‖(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y‖ₑ := by
    simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hK _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hK y) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_integrand_le hM hr0 ht.1 q _ x)
  have h5 (y : TorusSite M.N) : Measurable fun q => ‖(M.smooth r *ᵥ M.meanGrad (.ofReal t) F q) y‖ₑ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun z _ => ((measurable_fderiv_apply_const ℝ (fun k => ∫ η, F η ∂M.etaLaw (.ofReal t) k) (Pi.single z 1)).const_mul (M.smooth r y z))).enorm
  rw [mul_div_right_comm, enorm_mul, Real.enorm_of_nonneg hα]
  refine (mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono h4)) _).trans_eq ?_
  rw [lintegral_finsetSum _ fun y _ => (h5 y).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lintegral_const_mul _ (h5 y), ← mul_assoc, ← ENNReal.ofReal_mul hα, chainResponse_eq ht0]
  congr 2
  ring

end Phi44Eps.Proofs.CostBounds
