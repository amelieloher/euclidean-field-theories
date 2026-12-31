module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Variance.Mixture
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The smoothed gradient of a conditional mean at one length

Paper `paper/phi44eps.tex`, Lemma 16.7 (line 6464) and e.obs.deriv (line 6225). For a length `t > s₀` the vector `K_t^{1/2} ∂E_{t,k}[F]` (`gradVec`) is linear in `F ∈ L²`, and its square is at most
`C_t var_{t,k}(F)`, where `C_t` does not depend on `k`: the gradient is a matrix times the covariances of `F` with `η`, and the variances of `η` are bounded in `k` by e.obs.Xi. So the mean square `gradSq` of this vector
over `h_t` is finite, and `F ↦ gradSq F` is a continuous quadratic form on `L²(R,h)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ObsVariance

variable (M : ObsModel)

/-- `K_t^{1/2} ∂E_{t,k}[F]`. -/
@[expose] noncomputable def gradVec (t : ℝ) (F : M.Fld × M.Fld → ℝ) (k : M.Fld) : M.Fld := M.smooth t *ᵥ M.meanGradPair (.ofReal t) F k

/-- `E_{R,h}[|K_t^{1/2} ∂E_{t,h_t}[F]|²]`. -/
@[expose] noncomputable def gradSq (R : ℝ≥0∞) (h : M.Fld) (F : M.Fld × M.Fld → ℝ) (t : ℝ) : ℝ := ∫ k, sqNorm (gradVec M t F k) ∂M.obsLaw t R h

/-- `var_{R,h}(E_{t,h_t}[F])`. -/
@[expose] noncomputable def meanVar (R : ℝ≥0∞) (h : M.Fld) (F : M.Fld × M.Fld → ℝ) (t : ℝ) : ℝ := Var[fun k => ∫ p, F p ∂M.fieldEtaLaw (.ofReal t) k; M.obsLaw t R h]

/-! ### Algebra -/

section Algebra

variable {N : ℕ} [NeZero N]

theorem sqNorm_nonneg' (a : TorusField N) : 0 ≤ sqNorm a := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem abs_sq_sub_sq_le (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) : |a ^ 2 - b ^ 2| ≤ δ * b ^ 2 + (1 + δ⁻¹) * (a - b) ^ 2 := by
  have h1 : 2 * |b * (a - b)| ≤ δ * b ^ 2 + δ⁻¹ * (a - b) ^ 2 := by
    have h2 : δ * b ^ 2 + δ⁻¹ * (a - b) ^ 2 - 2 * |b * (a - b)| = δ * (|b| - δ⁻¹ * |a - b|) ^ 2 := by
      rw [abs_mul, ← sq_abs b, ← sq_abs (a - b)]
      field_simp
      ring
    nlinarith [mul_nonneg hδ.le (sq_nonneg (|b| - δ⁻¹ * |a - b|))]
  have h3 : a ^ 2 - b ^ 2 = 2 * (b * (a - b)) + (a - b) ^ 2 := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg (a - b))]
  linarith

theorem abs_sqNorm_sub_le (a b : TorusField N) {δ : ℝ} (hδ : 0 < δ) : |sqNorm a - sqNorm b| ≤ δ * sqNorm b + (1 + δ⁻¹) * sqNorm (a - b) := by
  simp only [sqNorm, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => abs_sq_sub_sq_le (a x) (b x) hδ)

theorem sqNorm_mulVec_le (B : Matrix (TorusSite N) (TorusSite N) ℝ) (c : TorusField N) : sqNorm (B *ᵥ c) ≤ (∑ x, ∑ y, B x y ^ 2) * sqNorm c := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B x) c

end Algebra

variable {M}

/-! ### One value of the observation -/

/-- The matrix `K_t^{1/2} (θΣ_t)⁻¹`. -/
private noncomputable def gradMat (M : ObsModel) (t : ℝ) : M.Mat := M.smooth t * (M.θ • M.mobility (.ofReal t))⁻¹

private theorem gradVec_eq (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) {k : M.Fld} {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal t) k)) :
    gradVec M t F k = gradMat M t *ᵥ fun x => cov[fun p => p.2 x, F; M.fieldEtaLaw (.ofReal t) k] := by
  rw [gradVec, ((meanDerivative M hM t k ht).1 F hF).2, Matrix.mulVec_mulVec]
  rfl

private theorem isBase_ofReal (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) (k : M.Fld) : M.IsBase (.ofReal t) k := by
  have h0 := hM.s₀_pos.trans ht
  exact ⟨⟨ENNReal.ofReal_pos.2 h0, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff h0).2 ht⟩

theorem isProbabilityMeasure_fieldEtaLaw (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) : IsProbabilityMeasure (M.fieldEtaLaw R h) :=
  ObsLaws.isProbabilityMeasure_pairLaw hM.param.1 M.s₀ R h

theorem isProbabilityMeasure_obsLaw (hM : M.IsAdmissible) (t : ℝ) (R : ℝ≥0∞) (h : M.Fld) : IsProbabilityMeasure (M.obsLaw t R h) :=
  ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 t R h

theorem memLp_eta (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => p.2 x) 2 (M.fieldEtaLaw R h) := by
  have hθ := ObsLaws.θ_pos hM
  have h1 := ((obsCovariance M hM R h hb).1 (Pi.single x 1) 2 (by simp)).const_mul M.θ
  have e : (fun η : M.Fld => M.θ * M.obs (Pi.single x 1) η) = fun η => η x := by
    funext η
    rw [ObsModel.obs, single_one_dotProduct, mul_inv_cancel_left₀ hθ.ne']
  rw [e] at h1
  exact (memLp_map_measure_iff (μ := M.fieldEtaLaw R h) (f := Prod.snd) h1.aestronglyMeasurable measurable_snd.aemeasurable).1 h1

/-- The variance of `η(x)` is bounded in the observation. -/
private theorem exists_var_eta_le (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : M.Fld) (x : TorusSite M.N), Var[fun p => p.2 x; M.fieldEtaLaw (.ofReal t) k] ≤ D := by
  have hθ := ObsLaws.θ_pos hM
  refine ⟨M.θ ^ 2 * ∑ x, |M.xi (.ofReal t) x x|, by positivity, fun k x => ?_⟩
  have h1 := ((obsCovariance M hM _ k (isBase_ofReal hM ht k)).2 x x).2.2
  have e : M.obs (Pi.single x 1) = fun η => M.θ⁻¹ * η x := by
    funext η
    rw [ObsModel.obs, single_one_dotProduct]
  have h2 : Var[fun p => p.2 x; M.fieldEtaLaw (.ofReal t) k] = Var[fun η : M.Fld => η x; M.etaLaw (.ofReal t) k] :=
    (variance_map (μ := M.fieldEtaLaw (.ofReal t) k) (Y := Prod.snd) (X := fun η : M.Fld => η x) (measurable_pi_apply x).aemeasurable measurable_snd.aemeasurable).symm
  rw [e, covariance_self (((measurable_pi_apply x).const_mul _).aemeasurable), variance_const_mul] at h1
  rw [h2]
  have h3 : M.xi (.ofReal t) x x ≤ ∑ x, |M.xi (.ofReal t) x x| := (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |M.xi (.ofReal t) x x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg M.θ)
  refine le_trans (le_of_eq ?_) h4
  field_simp

/-- **The bound by the conditional variance.** -/
theorem exists_sqNorm_gradVec_le (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : M.Fld) (F : M.Fld × M.Fld → ℝ), MemLp F 2 (M.fieldEtaLaw (.ofReal t) k) → sqNorm (gradVec M t F k) ≤ C * Var[F; M.fieldEtaLaw (.ofReal t) k] := by
  obtain ⟨D, hD, h⟩ := exists_var_eta_le hM ht
  refine ⟨(∑ x, ∑ y, gradMat M t x y ^ 2) * (Fintype.card (TorusSite M.N) * D), by positivity, fun k F hF => ?_⟩
  have hP := isProbabilityMeasure_fieldEtaLaw hM (.ofReal t) k
  rw [gradVec_eq hM ht hF, mul_assoc]
  refine (sqNorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 (x : TorusSite M.N) : cov[fun p => p.2 x, F; M.fieldEtaLaw (.ofReal t) k] ^ 2 ≤ D * Var[F; M.fieldEtaLaw (.ofReal t) k] :=
    (sq_covariance_le (memLp_eta hM (isBase_ofReal hM ht k) x) hF).trans (mul_le_mul_of_nonneg_right (h k x) (variance_nonneg _ _))
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem gradVec_add (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) {k : M.Fld} {F F' : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal t) k))
    (hF' : MemLp F' 2 (M.fieldEtaLaw (.ofReal t) k)) : gradVec M t (F + F') k = gradVec M t F k + gradVec M t F' k := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM (.ofReal t) k
  rw [gradVec_eq hM ht hF, gradVec_eq hM ht hF', gradVec_eq hM ht (hF.add hF'), ← Matrix.mulVec_add]
  congr 1
  funext x
  exact covariance_add_right (memLp_eta hM (isBase_ofReal hM ht k) x) hF hF'

theorem gradVec_sub (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ < t) {k : M.Fld} {F F' : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal t) k))
    (hF' : MemLp F' 2 (M.fieldEtaLaw (.ofReal t) k)) : gradVec M t (F - F') k = gradVec M t F k - gradVec M t F' k := by
  have h := gradVec_add hM ht (hF.sub hF') hF'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-! ### The mean over the observation -/

section Mean

variable {R : ℝ≥0∞} {h : M.Fld} {t : ℝ}

theorem ae_memLp_fieldEtaLaw (hM : M.IsAdmissible) (hb : IsChainBase R h) (ht : M.s₀ ≤ t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) :
    ∀ᵐ k ∂M.obsLaw t R h, MemLp F 2 (M.fieldEtaLaw (.ofReal t) k) := by
  obtain ⟨κ, _, e, hκ⟩ := exists_fieldEtaKernel hM ht
  rw [hκ R h hb hR] at hF
  simpa only [e] using ae_memLp hF

/-- **The variance is the mean of the conditional variance and the variance of the conditional mean.** -/
theorem variance_eq (hM : M.IsAdmissible) (hb : IsChainBase R h) (ht : M.s₀ ≤ t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) :
    Integrable (fun k => Var[F; M.fieldEtaLaw (.ofReal t) k]) (M.obsLaw t R h) ∧
      Var[F; M.fieldEtaLaw R h] = ∫ k, Var[F; M.fieldEtaLaw (.ofReal t) k] ∂M.obsLaw t R h + meanVar M R h F t := by
  obtain ⟨κ, _, e, hκ⟩ := exists_fieldEtaKernel hM ht
  have hP := isProbabilityMeasure_obsLaw hM t R h
  rw [hκ R h hb hR] at hF ⊢
  have h1 := total_variance hF
  simp only [e] at h1
  exact h1

theorem covariance_eq (hM : M.IsAdmissible) (hb : IsChainBase R h) (ht : M.s₀ ≤ t) (hR : .ofReal t ≤ R) {F F' : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h))
    (hF' : MemLp F' 2 (M.fieldEtaLaw R h)) : Integrable (fun k => cov[F, F'; M.fieldEtaLaw (.ofReal t) k]) (M.obsLaw t R h) := by
  obtain ⟨κ, _, e, hκ⟩ := exists_fieldEtaKernel hM ht
  have hP := isProbabilityMeasure_obsLaw hM t R h
  rw [hκ R h hb hR] at hF hF'
  simpa only [e] using (total_covariance hF hF').1

theorem memLp_condMean (hM : M.IsAdmissible) (hb : IsChainBase R h) (ht : M.s₀ ≤ t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) :
    MemLp (fun k => ∫ p, F p ∂M.fieldEtaLaw (.ofReal t) k) 2 (M.obsLaw t R h) ∧ ∫ k, ∫ p, F p ∂M.fieldEtaLaw (.ofReal t) k ∂M.obsLaw t R h = ∫ p, F p ∂M.fieldEtaLaw R h := by
  obtain ⟨κ, _, e, hκ⟩ := exists_fieldEtaKernel hM ht
  have hP := isProbabilityMeasure_obsLaw hM t R h
  rw [hκ R h hb hR] at hF ⊢
  have h1 := memLp_mean hF
  have h2 := integral_mean (hF.integrable one_le_two)
  simp only [e] at h1 h2
  exact ⟨h1, h2⟩

theorem meanVar_nonneg (F : M.Fld × M.Fld → ℝ) : 0 ≤ meanVar M R h F t := variance_nonneg _ _

theorem meanVar_le (hM : M.IsAdmissible) (hb : IsChainBase R h) (ht : M.s₀ ≤ t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) :
    meanVar M R h F t ≤ Var[F; M.fieldEtaLaw R h] := by
  rw [(variance_eq hM hb ht hR hF).2]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => variance_nonneg _ _)

theorem aestronglyMeasurable_gradVec (hM : M.IsAdmissible) (hb : M.IsBase R h) (ht : M.s₀ < t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h))
    (x : TorusSite M.N) : AEStronglyMeasurable (fun k => gradVec M t F k x) (M.obsLaw t R h) := by
  have h1 : AEStronglyMeasurable (fun k => ∑ y, gradMat M t x y * cov[fun p => p.2 y, F; M.fieldEtaLaw (.ofReal t) k]) (M.obsLaw t R h) :=
    Finset.aestronglyMeasurable_fun_sum _ fun y _ => (covariance_eq hM hb.chain ht.le hR (memLp_eta hM hb y) hF).aestronglyMeasurable.const_mul _
  refine h1.congr ?_
  filter_upwards [ae_memLp_fieldEtaLaw hM hb.chain ht.le hR hF] with k hk
  rw [gradVec_eq hM ht hk]
  rfl

theorem integrable_gradVec (hM : M.IsAdmissible) (hb : M.IsBase R h) (ht : M.s₀ < t) (hR : .ofReal t ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) :
    Integrable (fun k => sqNorm (gradVec M t F k)) (M.obsLaw t R h) := by
  obtain ⟨C, -, h1⟩ := exists_sqNorm_gradVec_le hM ht
  refine ((variance_eq hM hb.chain ht.le hR hF).1.const_mul C).mono' (Finset.aestronglyMeasurable_fun_sum _ fun x _ => (aestronglyMeasurable_gradVec hM hb ht hR hF x).pow 2) ?_
  filter_upwards [ae_memLp_fieldEtaLaw hM hb.chain ht.le hR hF] with k hk
  rw [Real.norm_of_nonneg (sqNorm_nonneg' _)]
  exact h1 k F hk

theorem gradSq_nonneg (F : M.Fld × M.Fld → ℝ) : 0 ≤ gradSq M R h F t := integral_nonneg fun _ => sqNorm_nonneg' _

theorem exists_gradSq_le (hM : M.IsAdmissible) (hb : M.IsBase R h) (ht : M.s₀ < t) (hR : .ofReal t ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw R h) → gradSq M R h F t ≤ C * Var[F; M.fieldEtaLaw R h] := by
  obtain ⟨C, hC, h1⟩ := exists_sqNorm_gradVec_le hM ht
  refine ⟨C, hC, fun F hF => ?_⟩
  obtain ⟨h2, h3⟩ := variance_eq hM hb.chain ht.le hR hF
  have h4 : gradSq M R h F t ≤ ∫ k, C * Var[F; M.fieldEtaLaw (.ofReal t) k] ∂M.obsLaw t R h := by
    refine integral_mono_ae (integrable_gradVec hM hb ht hR hF) (h2.const_mul C) ?_
    filter_upwards [ae_memLp_fieldEtaLaw hM hb.chain ht.le hR hF] with k hk using h1 k F hk
  rw [integral_const_mul] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [h3]
  exact le_add_of_nonneg_right (meanVar_nonneg F)

/-- `gradSq` is a quadratic form: the difference of two values. -/
theorem abs_gradSq_sub_le (hM : M.IsAdmissible) (hb : M.IsBase R h) (ht : M.s₀ < t) (hR : .ofReal t ≤ R) {F F' : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h))
    (hF' : MemLp F' 2 (M.fieldEtaLaw R h)) {δ : ℝ} (hδ : 0 < δ) :
    |gradSq M R h F t - gradSq M R h F' t| ≤ δ * gradSq M R h F' t + (1 + δ⁻¹) * gradSq M R h (F - F') t := by
  have i := integrable_gradVec hM hb ht hR hF
  have i' := integrable_gradVec hM hb ht hR hF'
  have j := integrable_gradVec hM hb ht hR (hF.sub hF')
  rw [gradSq, gradSq, gradSq, ← integral_sub i i', ← integral_const_mul, ← integral_const_mul, ← integral_add (i'.const_mul _) (j.const_mul _)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (i.sub i').abs ((i'.const_mul _).add (j.const_mul _)) ?_)
  filter_upwards [ae_memLp_fieldEtaLaw hM hb.chain ht.le hR hF, ae_memLp_fieldEtaLaw hM hb.chain ht.le hR hF'] with k hk hk'
  simp only [gradVec_sub hM ht hk hk']
  exact abs_sqNorm_sub_le _ _ hδ

end Mean

end Phi44Eps.Proofs.ObsVariance
