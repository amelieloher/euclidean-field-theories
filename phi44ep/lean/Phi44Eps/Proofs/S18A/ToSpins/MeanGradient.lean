module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Root
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S15.Poincare.Gradient
import Phi44Eps.Proofs.S15.Poincare.Main
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S16.Windows.Bounds

/-!
# The conditional mean of a function of the spins

Paper `paper/phi44eps.tex`, lines 7934–7944, the proof of Lemma 18.5(ii). For a test function `F` of the spins let `u(η) = 𝔼_{s₀,η}[F]` (`condMean`), a function of the observation `η = h_{s₀}`. Then `u` is in the form domain of `𝒟_{r,h}`
with `∇u = θ ∂u` (`condMean_hasGradient`), the gradient of `𝔼_{r,k}[u] = 𝔼_{r,k}[F]` in the source is `cov_{r,h}(φ, F)` (`meanGrad_condMean`), and `𝒟_{r,h}(u) ≤ θ² χ e^{χ(1+|λ|)} 𝔼_{r,h}[|∂F|²]`, where `χ` is the susceptibility
at the length `s₀` (`energy_condMean_le`).

For the last bound, `Σ_r ≤ K_{s₀}` gives `𝒟_{r,h}(u) ≤ θ² 𝔼_{r,h}[|K_{s₀}^{1/2} ∂u|²]`, the gradient of a conditional mean is bounded by `χ` times the conditional variance, and the latter by the Poincaré inequality.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.ToSpins

variable {M : ObsModel}

/-- `u(η) = 𝔼_{s₀,η}[F]`. -/
@[expose] noncomputable def condMean (M : ObsModel) (F : M.Fld → ℝ) (η : M.Fld) : ℝ := ∫ φ, F φ ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ η

/-- The susceptibility at the length `s₀`. -/
@[expose] noncomputable def chi (M : ObsModel) : ℝ := ∑ x, twoPoint (torusCutLaw M.N M.ε M.g M.lam M.s₀ 0) x

theorem chi_nonneg (hM : M.IsAdmissible) : 0 ≤ chi M := Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hM.ε_nonneg hM.ε_le hM.param hM.s₀_pos x

/-- A test function is bounded. -/
private theorem exists_bound {X : Type} [Fintype X] (F : SpinTestFunction X) : ∃ C : ℝ, ∀ φ, |F.1 φ| ≤ C := F.2.2.exists_bound_of_continuous F.2.1.continuous

/-- The mean of a test function is `C¹` in the source, and its gradient is the covariance with the field. -/
private theorem mean_deriv (hM : M.IsAdmissible) {t : ℝ} (ht : 0 < t) (F : SpinTestFunction (TorusSite M.N)) :
    ContDiff ℝ 1 (fun k => ∫ φ, F.1 φ ∂torusCutLaw M.N M.ε M.g M.lam t k) ∧
      ∀ k x, spinGradient (fun k => ∫ φ, F.1 φ ∂torusCutLaw M.N M.ε M.g M.lam t k) k x = cov[fun φ => φ x, F.1; torusCutLaw M.N M.ε M.g M.lam t k] := by
  obtain ⟨C, hC⟩ := exists_bound F
  obtain ⟨h1, h2⟩ := meanSourceDerivative (TorusSite M.N) M.g (-M.lam) _ hM.param (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam ht).1 F.1 F.2.1.continuous
    ⟨C, 0, fun φ => by simpa using hC φ⟩
  exact ⟨h1, fun k => (h2 k).2⟩

/-- `𝔼_{r,k}[u] = 𝔼_{r,k}[F]`. -/
private theorem integral_condMean_eq (hM : M.IsAdmissible) {r : ℝ} (hr : M.s₀ < r) (F : SpinTestFunction (TorusSite M.N)) (k : M.Fld) :
    ∫ η, condMean M F.1 η ∂M.etaLaw (.ofReal r) k = ∫ φ, F.1 φ ∂torusCutLaw M.N M.ε M.g M.lam r k := by
  have hP : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam r k) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  exact (Poincare.integral_condMean hM.ε_nonneg hM.ε_le hM.param.1 hM.s₀_pos hr.le k (F.2.1.continuous.integrable_of_hasCompactSupport F.2.2)).2

/-- The gradient of the mean of `u` in the source is the covariance of the field with `F`. -/
theorem meanGrad_condMean (hM : M.IsAdmissible) {r : ℝ} (hr : M.s₀ < r) (F : SpinTestFunction (TorusSite M.N)) (h : M.Fld) (x : TorusSite M.N) :
    M.meanGrad (.ofReal r) (condMean M F.1) h x = cov[fun φ => φ x, F.1; torusCutLaw M.N M.ε M.g M.lam r h] := by
  rw [ObsModel.meanGrad, funext (integral_condMean_eq hM hr F)]
  exact (mean_deriv hM (hM.s₀_pos.trans hr) F).2 h x

/-- `u` is in the form domain, and `∇u = θ ∂u`. -/
theorem condMean_hasGradient (hM : M.IsAdmissible) {r : ℝ} (hr : M.s₀ < r) (F : SpinTestFunction (TorusSite M.N)) (h : M.Fld) :
    M.HasGradient (.ofReal r) h (condMean M F.1) fun η => M.θ • spinGradient (condMean M F.1) η := by
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal r) h
  obtain ⟨C, hC⟩ := exists_bound F
  obtain ⟨h1, h2⟩ := mean_deriv hM hM.s₀_pos F
  have hPs (k : M.Fld) : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam M.s₀ k) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  refine smoothInFormDomain M hM _ h (MeanDeriv.isBase_ofReal hM hr h) _ h1 (.of_bound h1.continuous.aestronglyMeasurable C (ae_of_all _ fun η => ?_)) fun x => ?_
  · refine (norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans_eq ?_
    rw [probReal_univ, mul_one]
  · have hc : Continuous fun η => spinGradient (condMean M F.1) η x := (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine .of_bound hc.aestronglyMeasurable √(fieldCov (torusCutLaw M.N M.ε M.g M.lam M.s₀ 0) x x * C ^ 2) (ae_of_all _ fun η => Real.abs_le_sqrt ?_)
    have hF : MemLp F.1 2 (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
    have h3 := ObsVariance.sq_covariance_le (FieldCovariance.memLp_apply hM.param.1 (-M.lam) _ η x) hF
    have h4 : Var[fun φ : M.Fld => φ x; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] ≤ fieldCov (torusCutLaw M.N M.ε M.g M.lam M.s₀ 0) x x := by
      rw [← covariance_self (measurable_pi_apply x).aemeasurable]
      exact (SourceTangent.fieldCov_bounds hM.ε_nonneg hM.ε_le hM.param hM.s₀_pos η x x).2
    have h5 : Var[F.1; torusCutLaw M.N M.ε M.g M.lam M.s₀ η] ≤ C ^ 2 := by
      refine (variance_le_expectation_sq hF.aestronglyMeasurable).trans ?_
      refine (integral_mono hF.integrable_sq (integrable_const (C ^ 2)) fun φ => sq_le_sq' (abs_le.1 (hC φ)).1 (abs_le.1 (hC φ)).2).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    change spinGradient (fun k => ∫ φ, F.1 φ ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ k) η x ^ 2 ≤ _
    rw [h2]
    exact h3.trans (mul_le_mul h4 h5 (variance_nonneg _ _) ((variance_nonneg _ _).trans h4))

/-- `⟨v, Σ_r v⟩ ≤ |K_{s₀}^{1/2} v|²`. -/
private theorem mobility_form_le_smooth (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (v : M.Fld) :
    v ⬝ᵥ (M.mobility R *ᵥ v) ≤ sqNorm (halfSmoothMatrix M.N M.s₀ *ᵥ v) := by
  have h₀ := hM.s₀_pos
  have hθ := ObsForm.θ_pos hM
  have h₁ := (obsWindowBounds M hM (M.s₀ / 2) M.s₀ R (by positivity) (by linarith only [h₀]) hb.lt.le).2.1
  have h₂ := (Matrix.le_iff.1 h₁).dotProduct_mulVec_nonneg v
  change 0 ≤ v ⬝ᵥ ((M.θ • smoothMatrix M.N M.s₀ - M.window M.s₀ R) *ᵥ v) at h₂
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at h₂
  rw [ObsModel.mobility, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hθ, Scale.sqNorm_halfSmooth]
  refine h₂.trans_eq (congrArg _ ?_)
  simp only [dotProduct, Matrix.mulVec, smoothMatrix, Matrix.circulant_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- `|K_{s₀}^{1/2} ∂u|² ≤ χ e^{χ(1+|λ|)} 𝔼_{s₀,η}[|∂F|²]`. -/
private theorem sqNorm_condMean_le (hM : M.IsAdmissible) (hε : 0 < M.ε) (hg : M.g < ⊤) (F : SpinTestFunction (TorusSite M.N)) (η : M.Fld) :
    sqNorm (halfSmoothMatrix M.N M.s₀ *ᵥ spinGradient (condMean M F.1) η) ≤
      chi M * (Real.exp (chi M * (1 + |M.lam|)) * ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ η) := by
  have hP : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  obtain ⟨C, hC⟩ := exists_bound F
  have h1 := Poincare.scaleGradientSq_le ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param M.s₀ hM.s₀_pos le_rfl F.2.1.continuous hC η
  rw [scaleGradientSq, funext (Poincare.scaleMean_fst M.s₀ hM.s₀_pos F.2.1.continuous.measurable)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (chi_nonneg hM))
  obtain ⟨f, W, hf, hW, hfW⟩ : ∃ (f : Lp ℝ 2 (torusCutLaw M.N M.ε M.g M.lam M.s₀ η)) (W : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (torusCutLaw M.N M.ε M.g M.lam M.s₀ η)),
      f =ᵐ[torusCutLaw M.N M.ε M.g M.lam M.s₀ η] F.1 ∧ W =ᵐ[torusCutLaw M.N M.ε M.g M.lam M.s₀ η] FormDomain.gradE F.1 ∧ InFormDomain (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) f W := by
    obtain ⟨a1, a2, a3⟩ := FormDomain.hasFormGradient_testFunction (μ := torusCutLaw M.N M.ε M.g M.lam M.s₀ η) F
    exact ⟨a1.toLp _, a2.toLp _, a1.coeFn_toLp, a2.coeFn_toLp, a3⟩
  have h2 := poincareAtSource M.ε ⟨hε, hM.ε_le⟩ M.g hM.param.1 hg M.lam M.N M.s₀ η hM.s₀_pos f W hfW
  rw [variance_congr hf, integral_congr_ae (hW.mono fun φ h => congrArg (fun z => ‖z‖ ^ 2) h)] at h2
  exact h2

/-- **The energy of the conditional mean**: `𝒟_{r,h}(u) ≤ θ² χ e^{χ(1+|λ|)} 𝔼_{r,h}[|∂F|²]`. -/
theorem energy_condMean_le (hM : M.IsAdmissible) (hε : 0 < M.ε) (hg : M.g < ⊤) {r : ℝ} (hr : M.s₀ < r) (F : SpinTestFunction (TorusSite M.N)) (h : M.Fld) :
    M.energy (.ofReal r) h (fun η => M.θ • spinGradient (condMean M F.1) η) (fun η => M.θ • spinGradient (condMean M F.1) η) ≤
      M.θ ^ 2 * (chi M * Real.exp (chi M * (1 + |M.lam|))) * dirichletEnergy 1 (torusCutLaw M.N M.ε M.g M.lam r h) F.1 := by
  have hP : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam r h) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  have hb := MeanDeriv.isBase_ofReal hM hr h
  obtain ⟨-, a2, -⟩ := FormDomain.hasFormGradient_testFunction (μ := torusCutLaw M.N M.ε M.g M.lam r h) F
  have e : dirichletEnergy 1 (torusCutLaw M.N M.ε M.g M.lam r h) F.1 = ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLaw M.N M.ε M.g M.lam r h := by
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, FormDomain.gradE]
  obtain ⟨i1, e1⟩ := Poincare.integral_condMean hM.ε_nonneg hM.ε_le hM.param.1 hM.s₀_pos hr.le h ((memLp_two_iff_integrable_sq_norm a2.aestronglyMeasurable).1 a2)
  rw [e, ← e1, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun η => ?_) (i1.const_mul _) (ae_of_all _ fun η => ?_)
  · simpa using (ObsForm.mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg (M.θ • spinGradient (condMean M F.1) η)
  · have h1 := (mobility_form_le_smooth hM hb _).trans (sqNorm_condMean_le hM hε hg F η)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M.θ)
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring

end Phi44Eps.Proofs.ToSpins
