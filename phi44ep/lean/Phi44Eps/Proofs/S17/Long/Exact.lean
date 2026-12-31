module

public import Phi44Eps.Proofs.S17.Long.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.ByParts
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Noise.Fixed
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S9.Chain.Coarse

/-!
# The identity e.junc.exact

Paper `paper/phi44eps.tex`, line 7326. The function `f_s` and its gradient are square integrable for the law of `h_s` (`memLp_fmn`), so `f_s` can be used as the test function in the two integrations by parts of
`ByParts`: `κ E[f_s²] = E[⟨D_{s,R}(E[∇U_b|h_s] - κA b), ∂f_s⟩]` (`exact_identity`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

open NoiseLayer

variable {M : ObsModel}

/-! ### The function `f_s` -/

/-- The fast part has a fourth moment. -/
theorem memLp_fast (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) : MemLp (M.fast R h κ b) 4 (M.etaLaw R h) := by
  obtain ⟨-, h1, h2⟩ := slowPartMoments M hM R h hb κ hκ b 4 (by norm_num) (by simp)
  exact h1.trans_lt (ENNReal.mul_lt_top (by simp) h2)

/-- `E[F|h_s]` is square integrable. -/
theorem memLp_etaMean (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R) {h : M.Fld} {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw (.ofReal R) h)) :
    MemLp (fun q => ∫ η, F η ∂M.etaLaw (.ofReal s) q) 2 (M.obsLaw s (.ofReal R) h) := by
  have hs0 := hM.s₀_pos.trans hs
  have hP := isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hK := isMarkovKernel_obsKernel hM M.s₀ hs0
  have hmix : M.etaLaw (.ofReal R) h = obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal R) h :=
    obsLaw_eq_comp hM (isChainBase_ofReal (hs0.trans_le hsR) h) hM.s₀_pos hs.le (ENNReal.ofReal_le_ofReal hsR)
  have h1 := ObsResponse.memLp_mean (hmix ▸ hF)
  exact h1.ae_eq (.of_forall fun q => by simp only [obsKernel_apply hM M.s₀ hs0]; rfl)

theorem memLp_obsCoord (hM : M.IsAdmissible) {s R : ℝ} (hs : 0 < s) (hsR : s < R) (h : M.Fld) {p : ℝ≥0∞} (hp : p ≠ ⊤) (x : TorusSite M.N) : MemLp (fun q : M.Fld => q x) p (M.obsLaw s (.ofReal R) h) :=
  memLp_eta (M := rebase M s) (rebase_isAdmissible hM hs) (MeanDeriv.isBase_ofReal (rebase_isAdmissible hM hs) hsR h) hp x

/-- The mean `m_s(h_s)` of the spins given `h_s` is square integrable. -/
theorem memLp_spinMean (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) (h : M.Fld) (y : TorusSite M.N) : MemLp (fun q => M.mean (.ofReal s) q y) 2 (M.obsLaw s (.ofReal R) h) := by
  have hs0 := hM.s₀_pos.trans hs
  have h1 (x : TorusSite M.N) : MemLp (fun q : M.Fld => q x) 2 (M.obsLaw s (.ofReal R) h) := memLp_obsCoord hM hs0 hsR h (by simp) x
  have h2 (x : TorusSite M.N) : MemLp (fun q => ∫ η : M.Fld, η x ∂M.etaLaw (.ofReal s) q) 2 (M.obsLaw s (.ofReal R) h) :=
    memLp_etaMean hM hs hsR.le (memLp_eta hM (MeanDeriv.isBase_ofReal hM (hs.trans hsR) h) (by simp) x)
  have hD : IsUnit (M.window M.s₀ (.ofReal s)).det := ObsLaws.isUnit_det
    (ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos ((ENNReal.ofReal_lt_ofReal_iff hs0).2 hs))
  have e (q : M.Fld) : M.mean (.ofReal s) q = (M.window M.s₀ (.ofReal s))⁻¹ *ᵥ fun x => ∫ η : M.Fld, η x ∂M.etaLaw (.ofReal s) q - q x := by
    have h3 : (fun x => ∫ η : M.Fld, η x ∂M.etaLaw (.ofReal s) q - q x) = fieldMean (M.etaLaw (.ofReal s) q) - q := rfl
    rw [h3, ObsModel.etaLaw, (NaturalSize.obs_mean hM M.s₀ (.ofReal s) q).2, add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec]
  simp only [e]
  exact memLp_finsetSum _ fun x _ => ((h2 x).sub (h1 x)).const_mul _

/-- The noise `⟨b, h_s-h'-D m_s(h_s)⟩` is square integrable, for every matrix `D`. -/
theorem memLp_noise (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) (h h' b : M.Fld) (D : M.Mat) :
    MemLp (fun q => b ⬝ᵥ (q - h' - D *ᵥ M.mean (.ofReal s) q)) 2 (M.obsLaw s (.ofReal R) h) := by
  have hP := isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  exact memLp_finsetSum _ fun x _ => (((memLp_obsCoord hM (hM.s₀_pos.trans hs) hsR h (by simp) x).sub (memLp_const (h' x))).sub
    (memLp_finsetSum _ fun y _ => (memLp_spinMean hM hs hsR h y).const_mul _)).const_mul (b x)

/-- `f_s` and its gradient are square integrable for the law of `h_s`. -/
theorem memLp_fmn (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) {h : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 4 (M.etaLaw (.ofReal R) h)) (A : ℝ) (b : M.Fld) :
    MemLp (fmn M Y A R h b s) 2 (M.obsLaw s (.ofReal R) h) ∧ ∀ x, MemLp (fun q => spinGradient (fmn M Y A R h b s) q x) 2 (M.obsLaw s (.ofReal R) h) := by
  have hs0 := hM.s₀_pos.trans hs
  have hP := isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hP' := isProbabilityMeasure_obsLaw hM M.s₀ (.ofReal R) h
  have hY2 : MemLp Y 2 (M.etaLaw (.ofReal R) h) := MemLp.mono_exponent (μ := M.obsLaw M.s₀ (.ofReal R) h) hY (by norm_num)
  refine ⟨(memLp_etaMean hM hs hsR.le hY2).sub ((memLp_noise hM hs hsR h h b _).const_mul A), fun x => ?_⟩
  have hb (q : M.Fld) : M.IsBase (.ofReal s) q := MeanDeriv.isBase_ofReal hM hs q
  have hc : ContDiff ℝ 1 fun q => ∫ η, Y η ∂M.etaLaw (.ofReal s) q :=
    NoiseLayer.contDiff_mean hM hs (fun q => memLp_two hM hs hsR.le hY q) fun q x => memLp_eta_mul hM (hb q) (memLp_of_finer hM hs hsR hY q) x
  have h1 := memLp_meanGrad hM hs hsR.le hY2 (memLp_two hM hs hsR.le hY) hc x
  set w := M.window s (.ofReal R) *ᵥ b with hw
  let c : ℝ := |A| * (|b x| + ∑ y, M.cov (.ofReal s) x y * |w y|)
  have h2 : Continuous fun q => spinGradient (fmn M Y A R h b s) q x := ((contDiff_fmn hM hs hY A b hsR).continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine (h1.norm.add (memLp_const c)).mono h2.aestronglyMeasurable (.of_forall fun q => ?_)
  rw [(spinGradient_fmn hM hs hsR.le hY A b q).2]
  refine le_trans ?_ (le_abs_self _)
  have h3 : |(M.covAt (.ofReal s) q *ᵥ w) x| ≤ ∑ y, M.cov (.ofReal s) x y * |w y| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => by
    obtain ⟨a1, a2⟩ := SmoothGrad.covAt_bounds hM hs0 q x y
    rw [abs_mul, abs_of_nonneg a1]
    exact mul_le_mul_of_nonneg_right a2 (abs_nonneg _))
  change |M.meanGrad (.ofReal s) Y q x - A * (b x - (M.covAt (.ofReal s) q *ᵥ w) x)| ≤ |M.meanGrad (.ofReal s) Y q x| + c
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl h3)) (abs_nonneg _)

/-- **e.junc.exact** (line 7326): `κ E[f_s²] = E[⟨D_{s,R}(E[∇U_b|h_s] - κA b), ∂f_s⟩]`. With `A = ℓ^α` the number `κA` is `1/a`. -/
theorem exact_identity (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) {κ : ℝ} (hκ : 0 < κ) (A : ℝ) (h b : M.Fld) :
    κ * ∫ q, fmn M (M.fast (.ofReal R) h κ b) A R h b s q ^ 2 ∂M.obsLaw s (.ofReal R) h =
      ∫ q, (M.window s (.ofReal R) *ᵥ (M.condGrad s (M.slowGrad (.ofReal R) h κ b) q - (κ * A) • b)) ⬝ᵥ spinGradient (fmn M (M.fast (.ofReal R) h κ b) A R h b s) q ∂M.obsLaw s (.ofReal R) h := by
  have hb := MeanDeriv.isBase_ofReal hM (hs.trans hsR) h
  have hP := isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hP' := isProbabilityMeasure_obsLaw hM M.s₀ (.ofReal R) h
  have hY := memLp_fast hM hb hκ b
  set f := fmn M (M.fast (.ofReal R) h κ b) A R h b s with hf
  have hg : ContDiff ℝ 1 f := contDiff_fmn hM hs hY A b hsR
  obtain ⟨h1, h2⟩ := memLp_fmn hM hs hsR hY A b
  have p1 := pairing_fast hM hs hsR hg h1 h2 hκ b
  have p2 := pairing_noise hM (hM.s₀_pos.trans hs) hsR hg h1 h2 b
  have hY2 : MemLp (M.fast (.ofReal R) h κ b) 2 (M.etaLaw (.ofReal R) h) := MemLp.mono_exponent (μ := M.obsLaw M.s₀ (.ofReal R) h) hY (by norm_num)
  have i1 : Integrable (fun q => f q * ∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) q) (M.obsLaw s (.ofReal R) h) := h1.integrable_mul (memLp_etaMean hM hs hsR.le hY2)
  have i2 : Integrable (fun q => f q * (b ⬝ᵥ (q - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) q))) (M.obsLaw s (.ofReal R) h) := h1.integrable_mul (memLp_noise hM hs hsR h h b _)
  have hV (x : TorusSite M.N) : MemLp (fun q => M.condGrad s (M.slowGrad (.ofReal R) h κ b) q x) 2 (M.obsLaw s (.ofReal R) h) :=
    memLp_etaMean hM hs hsR.le (TwoScale.memLp_gradient hM (ObsForm.slow_hasGradient hM hb hκ b) x)
  have i3 : Integrable (fun q => (M.window s (.ofReal R) *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) q) ⬝ᵥ spinGradient f q) (M.obsLaw s (.ofReal R) h) :=
    integrable_finsetSum _ fun x _ => MemLp.integrable_mul (memLp_finsetSum _ fun y _ => (hV y).const_mul _) (h2 x)
  have i4 : Integrable (fun q => (M.window s (.ofReal R) *ᵥ b) ⬝ᵥ spinGradient f q) (M.obsLaw s (.ofReal R) h) :=
    integrable_finsetSum _ fun x _ => ((h2 x).integrable one_le_two).const_mul _
  have e1 (q : M.Fld) : κ * f q ^ 2 = κ * (f q * ∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) q) - (κ * A) * (f q * (b ⬝ᵥ (q - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) q))) := by
    have h3 : f q = (∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) q) - A * (b ⬝ᵥ (q - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) q)) := rfl
    calc κ * f q ^ 2 = κ * (f q * f q) := by rw [sq]
      _ = κ * (f q * ((∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) q) - A * (b ⬝ᵥ (q - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) q)))) := by rw [← h3]
      _ = _ := by ring
  have e2 (q : M.Fld) : (M.window s (.ofReal R) *ᵥ (M.condGrad s (M.slowGrad (.ofReal R) h κ b) q - (κ * A) • b)) ⬝ᵥ spinGradient f q =
      (M.window s (.ofReal R) *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) q) ⬝ᵥ spinGradient f q - (κ * A) * ((M.window s (.ofReal R) *ᵥ b) ⬝ᵥ spinGradient f q) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
  rw [← integral_const_mul]
  simp only [e1, e2]
  rw [integral_sub (i1.const_mul κ) (i2.const_mul _), integral_sub i3 (i4.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, p1, p2]

end Phi44Eps.Proofs.LongLengths
