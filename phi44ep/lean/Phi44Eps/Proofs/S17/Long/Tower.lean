module

public import Phi44Eps.Proofs.S17.Long.Exact
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Laws.Tower
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Noise.Fixed
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S9.Chain.Coarse

/-!
# The comparison functions at two lengths

Paper `paper/phi44eps.tex`, proof of Lemma 17.7, Step 2 (lines 7333–7342). `f_s(h_s) = E[f_t(h_t) | h_s]` for `t < s` (`fmn_tower`), since the noise at the length `t` has the noise at the length `s` as its conditional
mean. So `∂f_s` is the gradient of the mean of a function of the observation `h_t`, and with `h_t` in the place of `η` the smoothed gradient is bounded by the conditional second moment of `f_t` (`sqNorm_grad_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

open NoiseLayer

variable {M : ObsModel}

/-- The mean of `m_{s₀}(η)` is `m_s(k)`, for the law given `h_s = k`. -/
private theorem integral_spinMean_eta (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) (k : M.Fld) (y : TorusSite M.N) :
    ∫ q, M.mean (.ofReal M.s₀) q y ∂M.etaLaw (.ofReal s) k = M.mean (.ofReal s) k y := by
  have hb := MeanDeriv.isBase_ofReal hM hs k
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal s) k
  have h1 := (MeanDeriv.memLp_fst hM (.ofReal s) k y).integrable one_le_two
  have h2 := MeanDeriv.integral_fieldEtaLaw hM hb (f := fun p : M.Fld × M.Fld => p.1 y) h1
  have h4 : AEStronglyMeasurable (fun φ : M.Fld => φ y) ((M.fieldEtaLaw (.ofReal s) k).map Prod.fst) := (measurable_pi_apply y).aestronglyMeasurable
  have h3 : ∫ p, p.1 y ∂M.fieldEtaLaw (.ofReal s) k = M.mean (.ofReal s) k y := by
    have h5 := integral_map measurable_fst.aemeasurable h4
    rw [MeanDeriv.map_fst_fieldEtaLaw hM] at h5
    exact h5.symm
  rw [← h3, h2]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have e5 : M.spinLaw (.ofReal M.s₀) q = torusCutLaw M.N M.ε M.g M.lam M.s₀ q := ObsLaws.cutLawTop_ofReal hM.s₀_pos _
  change ∫ φ, φ y ∂M.spinLaw (.ofReal M.s₀) q = _
  rw [e5]

/-- The mean of `m_t(h_t)` is `m_s(k)`, for the law given `h_s = k`. -/
theorem integral_spinMean (hM : M.IsAdmissible) {t s : ℝ} (ht : M.s₀ < t) (hts : t < s) (k : M.Fld) (y : TorusSite M.N) :
    ∫ q, M.mean (.ofReal t) q y ∂M.obsLaw t (.ofReal s) k = M.mean (.ofReal s) k y :=
  integral_spinMean_eta (M := rebase M t) (rebase_isAdmissible hM (hM.s₀_pos.trans ht)) hts k y

/-- The smoothed gradient of a mean over `η` is bounded by the second moment. -/
private theorem sqNorm_meanGrad_le (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) {F : M.Fld → ℝ} {k : M.Fld} (hF : MemLp F 2 (M.etaLaw (.ofReal s) k)) :
    sqNorm (M.smooth s *ᵥ M.meanGrad (.ofReal s) F k) ≤ (2 * M.θ⁻¹ + M.chi (.ofReal s)) * ∫ q, F q ^ 2 ∂M.etaLaw (.ofReal s) k := by
  have h0 := hM.s₀_pos
  have hs1 : M.s₀ < s := by linarith
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal s) k
  have hF3 := MeanDeriv.memLp_comp_snd hF
  have h1 := smoothGradientBound.2 M hM s k hs (fun p => F p.2) hF3
  rw [((meanDerivative M hM s k hs1).2.1 F hF).2.2.1] at h1
  have hF4 : AEStronglyMeasurable (fun q => F q ^ 2) ((M.fieldEtaLaw (.ofReal s) k).map Prod.snd) := hF.aestronglyMeasurable.pow 2
  have h2 : Var[fun p : M.Fld × M.Fld => F p.2; M.fieldEtaLaw (.ofReal s) k] ≤ ∫ q, F q ^ 2 ∂M.etaLaw (.ofReal s) k :=
    (variance_le_expectation_sq hF3.aestronglyMeasurable).trans_eq (integral_map measurable_snd.aemeasurable hF4).symm
  exact h1.trans (mul_le_mul_of_nonneg_left h2
    (add_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 (ObsLaws.θ_pos hM).le)) (SmoothGrad.chi_nonneg hM (h0.trans hs1))))

/-- **The tower** (line 7335): `f_s(k) = E[f_t(h_t) | h_s = k]` for every `k`. -/
theorem fmn_tower (hM : M.IsAdmissible) {t s R : ℝ} (ht : M.s₀ < t) (hts : t < s) (hsR : s ≤ R) {h : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 4 (M.etaLaw (.ofReal R) h)) (A : ℝ) (b k : M.Fld) :
    MemLp (fmn M Y A R h b t) 2 (M.obsLaw t (.ofReal s) k) ∧ fmn M Y A R h b s k = ∫ q, fmn M Y A R h b t q ∂M.obsLaw t (.ofReal s) k := by
  have ht0 := hM.s₀_pos.trans ht
  have hs0 := ht0.trans hts
  have hP := isProbabilityMeasure_obsLaw hM t (.ofReal s) k
  have hK := isMarkovKernel_obsKernel hM M.s₀ ht0
  have hY2 := memLp_two hM (ht.trans hts) hsR hY k
  have hP' := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s) k
  have hle : ENNReal.ofReal t ≤ .ofReal s := ENNReal.ofReal_le_ofReal hts.le
  have m1 := memLp_etaMean hM ht hts.le hY2
  have m2 := memLp_noise hM ht hts k h b (M.window t (.ofReal R))
  refine ⟨m1.sub (m2.const_mul A), ?_⟩
  have e1 : ∫ q, ∫ η, Y η ∂M.etaLaw (.ofReal t) q ∂M.obsLaw t (.ofReal s) k = ∫ η, Y η ∂M.etaLaw (.ofReal s) k := by
    have hmix : M.etaLaw (.ofReal s) k = obsKernel M M.s₀ t ∘ₘ M.obsLaw t (.ofReal s) k := obsLaw_eq_comp hM (isChainBase_ofReal hs0 k) hM.s₀_pos ht.le hle
    have h1 : Integrable Y (obsKernel M M.s₀ t ∘ₘ M.obsLaw t (.ofReal s) k) := hmix ▸ hY2.integrable one_le_two
    rw [hmix, ← ObsResponse.integral_mean h1]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [obsKernel_apply hM M.s₀ ht0]
    rfl
  have ic (x : TorusSite M.N) : Integrable (fun q : M.Fld => q x) (M.obsLaw t (.ofReal s) k) := (memLp_obsCoord hM ht0 hts k (p := 2) (by simp) x).integrable one_le_two
  have im (y : TorusSite M.N) : Integrable (fun q => M.mean (.ofReal t) q y) (M.obsLaw t (.ofReal s) k) := (memLp_spinMean hM ht hts k y).integrable one_le_two
  have hadd : M.window t (.ofReal R) = M.window t (.ofReal s) + M.window s (.ofReal R) := Chain.window_add M.ε t hs0 _
  have e2 (x : TorusSite M.N) : ∫ q, (q - h - M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q) x ∂M.obsLaw t (.ofReal s) k = (k - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) k) x := by
    have h1 : ∫ q : M.Fld, q x ∂M.obsLaw t (.ofReal s) k = k x + (M.window t (.ofReal s) *ᵥ M.mean (.ofReal s) k) x := congrFun (NaturalSize.obs_mean hM t (.ofReal s) k).2 x
    have h2 : ∫ q, (M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q) x ∂M.obsLaw t (.ofReal s) k = (M.window t (.ofReal R) *ᵥ M.mean (.ofReal s) k) x := by
      simp only [Matrix.mulVec, dotProduct]
      rw [integral_finsetSum _ fun y _ => (im y).const_mul _]
      simp only [integral_const_mul, integral_spinMean hM ht hts]
    have i2 : Integrable (fun q => (M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q) x) (M.obsLaw t (.ofReal s) k) := integrable_finsetSum _ fun y _ => (im y).const_mul _
    have i3 : Integrable (fun q : M.Fld => q x - h x) (M.obsLaw t (.ofReal s) k) := (ic x).sub (integrable_const _)
    simp only [Pi.sub_apply]
    rw [integral_sub i3 i2, integral_sub (ic x) (integrable_const _), integral_const, probReal_univ, one_smul, h1, h2, hadd, Matrix.add_mulVec, Pi.add_apply]
    ring
  have ix (x : TorusSite M.N) : Integrable (fun q => (q - h - M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q) x) (M.obsLaw t (.ofReal s) k) :=
    ((ic x).sub (integrable_const _)).sub (integrable_finsetSum _ fun y _ => (im y).const_mul _)
  have e3 : ∫ q, b ⬝ᵥ (q - h - M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q) ∂M.obsLaw t (.ofReal s) k = b ⬝ᵥ (k - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) k) := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun x _ => (ix x).const_mul _]
    simp only [integral_const_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [e2 x]
  simp only [fmn]
  rw [integral_sub (m1.integrable one_le_two) ((m2.const_mul A).integrable one_le_two), integral_const_mul, e1, e3]

/-- **The smoothed gradient of `f_s`** (e.obs.smoothx with `h_t` in the place of `η`, line 7337). -/
theorem sqNorm_grad_le (hM : M.IsAdmissible) {t s R : ℝ} (ht : M.s₀ < t) (hts : 2 * t ≤ s) (hsR : s ≤ R) {h : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 4 (M.etaLaw (.ofReal R) h)) (A : ℝ) (b k : M.Fld) :
    ENNReal.ofReal (sqNorm (M.smooth s *ᵥ spinGradient (fmn M Y A R h b s) k)) ≤
      .ofReal (2 * (M.d t)⁻¹ + M.chi (.ofReal s)) * ∫⁻ q, .ofReal (fmn M Y A R h b t q ^ 2) ∂M.obsLaw t (.ofReal s) k := by
  have ht0 := hM.s₀_pos.trans ht
  have hts' : t < s := by linarith
  have hF2 := (fmn_tower hM ht hts' hsR hY A b k).1
  have e1 : fmn M Y A R h b s = fun k => ∫ q, fmn M Y A R h b t q ∂M.obsLaw t (.ofReal s) k := funext fun k => (fmn_tower hM ht hts' hsR hY A b k).2
  have h1 : sqNorm (M.smooth s *ᵥ spinGradient (fun k => ∫ q, fmn M Y A R h b t q ∂M.obsLaw t (.ofReal s) k) k) ≤
      (2 * (M.d t)⁻¹ + M.chi (.ofReal s)) * ∫ q, fmn M Y A R h b t q ^ 2 ∂M.obsLaw t (.ofReal s) k :=
    sqNorm_meanGrad_le (M := rebase M t) (rebase_isAdmissible hM ht0) hts hF2
  rw [← e1] at h1
  have hq : 0 ≤ 2 * (M.d t)⁻¹ + M.chi (.ofReal s) :=
    add_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 (Mobility.cutMass_nonneg (by linarith [hM.ε_le]) ht0))) (SmoothGrad.chi_nonneg hM (ht0.trans hts'))
  rw [← ofReal_integral_eq_lintegral_ofReal hF2.integrable_sq (.of_forall fun q => sq_nonneg _), ← ENNReal.ofReal_mul hq]
  exact ENNReal.ofReal_le_ofReal h1

end Phi44Eps.Proofs.LongLengths
