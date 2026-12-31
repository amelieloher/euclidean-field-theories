module

public import Phi44Eps.Statements.S18A.HeatBathStatements
public import Phi44Eps.Proofs.S18A.ToIsing.Segment
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S5.Sources.Finite
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The length of the heat-bath dynamics is at most that of the observation: Lemma A.3(i)

Paper `paper/phi44eps.tex`, `l.heatbath.transfer` (line 9413), proof lines 9419–9439. The base is `(∞,0)`: `η = D φ + ζ` with `D = D_{s₀} = θ Σ_∞`. Let `U` be the slow part of `X_{v₀}` and
`F(φ) = E[U(η) | φ]`. Then `⟨v₀,φ⟩ - F = E[Y | φ]` with the fast part `Y`, so its second moment is at most `𝔼[Y²]`. By `heatBathForm_mean_le` with `D ∂U = Σ_∞ ∇U = J`,
`𝓗(F) ≤ 4b e^{b/2} 𝔼[|J|²] ≤ 4b e^{b/2} 𝒟(U)`, since `D(0) ≤ θ ≤ 1`. (The first steps are as in Lemma 18.5(i).)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ToIsing

variable {M : ObsModel}

private theorem isBase_top (M : ObsModel) : M.IsBase ⊤ 0 := ⟨⟨ENNReal.zero_lt_top, fun _ => rfl⟩, ENNReal.ofReal_lt_top⟩

/-- The law of the spins for the base `(∞,0)` is the law without cutoff. -/
private theorem spinLaw_top (M : ObsModel) : torusCutLawTop M.N M.ε M.g M.lam ⊤ 0 = torusLaw M.N M.ε M.g M.lam 0 0 := by
  simp [torusCutLawTop, torusCutKernelTop]

/-- The law of the observation is the image of the product of the law of the spins and of the law of the noise. -/
private theorem map_law (M : ObsModel) : ((torusLaw M.N M.ε M.g M.lam 0 0).prod (centredGaussian (M.window M.s₀ ⊤))).map (fun p => 0 + M.window M.s₀ ⊤ *ᵥ p.1 + p.2) = M.etaLaw ⊤ 0 := by
  rw [← spinLaw_top]
  exact (ObsEnergy.torusObsLaw_eq_map M.ε M.g M.lam M.s₀ ⊤ 0).symm

/-- `Σ_∞ v₀ = v₀`. -/
private theorem mobility_zeroWave (hM : M.IsAdmissible) : M.mobility ⊤ *ᵥ zeroWave M.N = zeroWave M.N := by
  funext x
  have h1 : ∑ y, torusCutKernel M.N M.ε M.s₀ (x - y) = M.θ :=
    ((Equiv.subLeft x).sum_comp (torusCutKernel M.N M.ε M.s₀)).trans (Periodisation.sum_torusCutKernel M.N hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos)
  simp only [Matrix.mulVec, dotProduct, M.mobility_top_apply, zeroWave]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h1, inv_mul_cancel₀ (ObsForm.θ_pos hM).ne', one_mul]

/-- `θ⁻¹ ⟨v₀, D φ⟩ = ⟨v₀, φ⟩`. -/
private theorem obs_window (hM : M.IsAdmissible) (φ : M.Fld) : M.obs (zeroWave M.N) (M.window M.s₀ ⊤ *ᵥ φ) = fieldPairing (zeroWave M.N) φ := by
  have hθ := (ObsForm.θ_pos hM).ne'
  rw [ObsModel.obs, ← M.θ_smul_mobility hθ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hθ, ObsForm.mobility_symm hM (isBase_top M), mobility_zeroWave hM, dotProduct_comm,
    fieldPairing, tsum_fintype]
  rfl

/-- The noise is centred. -/
private theorem integral_centredGaussian_apply {X : Type} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (x : X) :
    Integrable (fun z : X → ℝ => z x) (centredGaussian S) ∧ ∫ z, z x ∂centredGaussian S = 0 := by
  have h1 : Integrable (fun y : EuclideanSpace ℝ X => y) (multivariateGaussian 0 S) := IsGaussian.integrable_id
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm h1
  rw [integral_id_multivariateGaussian] at h2
  have hm : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (multivariateGaussian 0 S) := (WithLp.measurable_ofLp 2 _).aemeasurable
  refine ⟨(integrable_map_measure (measurable_pi_apply x).aestronglyMeasurable hm).2 ((EuclideanSpace.proj (𝕜 := ℝ) x).integrable_comp h1), ?_⟩
  rw [centredGaussian, integral_map hm (measurable_pi_apply x).aestronglyMeasurable]
  simpa using h2

/-- The conditional mean of `X_{v₀}` given `φ`. -/
private theorem mean_obs (hM : M.IsAdmissible) (φ : M.Fld) : Integrable (fun z => M.obs (zeroWave M.N) (0 + M.window M.s₀ ⊤ *ᵥ φ + z)) (centredGaussian (M.window M.s₀ ⊤)) ∧
    ∫ z, M.obs (zeroWave M.N) (0 + M.window M.s₀ ⊤ *ᵥ φ + z) ∂centredGaussian (M.window M.s₀ ⊤) = fieldPairing (zeroWave M.N) φ := by
  have hν := ObsEnergy.isGaussian_centredGaussian (M.window M.s₀ ⊤)
  have h0 (x : TorusSite M.N) := integral_centredGaussian_apply (M.window M.s₀ ⊤) x
  have e (z : M.Fld) : M.obs (zeroWave M.N) (0 + M.window M.s₀ ⊤ *ᵥ φ + z) = fieldPairing (zeroWave M.N) φ + M.θ⁻¹ * ∑ x, zeroWave M.N x * z x := by
    rw [zero_add, ← obs_window hM, ObsModel.obs, ObsModel.obs, dotProduct_add, mul_add]
    rfl
  have h1 : Integrable (fun z : M.Fld => ∑ x, zeroWave M.N x * z x) (centredGaussian (M.window M.s₀ ⊤)) := integrable_finsetSum _ fun x _ => (h0 x).1.const_mul _
  simp only [e]
  refine ⟨(integrable_const _).add (h1.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (h1.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ fun x _ => (h0 x).1.const_mul _]
  simp only [integral_const_mul, (h0 _).2, mul_zero, Finset.sum_const_zero, add_zero]

/-- The mean of a linear function of the spins is zero. -/
private theorem integral_pairing_zero (hg : 0 < M.g) (v : M.Fld) : ∫ φ, fieldPairing v φ ∂torusLaw M.N M.ε M.g M.lam 0 0 = 0 := by
  have h1 : (torusLaw M.N M.ε M.g M.lam 0 0).map (fun φ => -φ) = torusLaw M.N M.ε M.g M.lam 0 (-0) := Sources.ferroLaw_map_neg hg _ _ (0 : M.Fld)
  rw [neg_zero] at h1
  have h2 := integral_map (μ := torusLaw M.N M.ε M.g M.lam 0 0) (φ := fun φ : M.Fld => -φ) measurable_neg.aemeasurable (f := fieldPairing v) (Variational.continuous_pairing v).aestronglyMeasurable
  have h3 (φ : M.Fld) : fieldPairing v (-φ) = -fieldPairing v φ := by simp [fieldPairing, tsum_fintype]
  rw [h1] at h2
  simp only [h3, integral_neg] at h2
  linarith

private theorem heatBathForm_nonneg {X : Type*} [Fintype X] [DecidableEq X] {b : ℝ} {J : Matrix X X ℝ} (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) {F : (X → ℝ) → ℝ} (hF : Measurable F) :
    0 ≤ heatBathForm (ferroLaw ⊤ b J h) F := by
  rw [HeatBath.heatBathForm_eq hb hJ h hF]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun σ _ => mul_nonneg (HeatBath.gibbs_pos b J h σ).le (sq_nonneg _)

/-- The diagonal entries of `D_{s₀}` are at most `θ`. -/
private theorem window_diag_le (hM : M.IsAdmissible) (x : TorusSite M.N) : M.window M.s₀ ⊤ x x ≤ M.θ := by
  obtain ⟨h1, h2⟩ := ((kernelRowSums M.ε ⟨hM.ε_nonneg, hM.ε_le⟩).2.2.2 M.N).2 M.s₀ hM.s₀_pos
  have h3 : M.window M.s₀ ⊤ x x = torusCutKernel M.N M.ε M.s₀ 0 := by
    have h4 := congrFun (congrFun (M.θ_smul_mobility (ObsForm.θ_pos hM).ne' ⊤) x) x
    rw [← h4, Matrix.smul_apply, M.mobility_top_apply, sub_self, smul_eq_mul, mul_inv_cancel_left₀ (ObsForm.θ_pos hM).ne']
  rw [h3]
  exact (Finset.single_le_sum (fun y _ => h1 y) (Finset.mem_univ 0)).trans_eq h2

/-- **The response of the heat-bath dynamics is at most that of the observation** (lines 9421–9439), up to a factor. -/
theorem heatBathResponse_le (hM : M.IsAdmissible) (hg : M.g = ⊤) (hθ1 : M.θ ≤ 1) {κ : ℝ} (hκ : 0 < κ) :
    torusHeatBathResponse M.ε M.lam M.N κ (zeroWave M.N) ≤ max 1 (4 * -M.lam * Real.exp (-M.lam / 2)) * M.zeroResponse ⊤ κ := by
  have hb := isBase_top M
  have hg0 := hM.param.1
  have hb0 : 0 < -M.lam := hM.param.2 hg
  have hθ := (ObsForm.θ_pos hM).ne'
  have hJ : (torusMatrix M.N M.ε M.lam 0).IsSymm := (Correlation.isFerromagnetic_torusMatrix ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam).1
  have hS : (M.window M.s₀ ⊤).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt
  have hμ : torusLaw M.N M.ε M.g M.lam 0 0 = ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0 := by rw [torusLaw, hg]
  have hP : IsProbabilityMeasure (ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0) := Signs.isProbabilityMeasure_ferroLaw_top _ _ _
  have hP' := ObsForm.isProbabilityMeasure_etaLaw hM ⊤ 0
  have hν := ObsEnergy.isGaussian_centredGaussian (M.window M.s₀ ⊤)
  have hτ : MeasurePreserving (fun p : M.Fld × M.Fld => 0 + M.window M.s₀ ⊤ *ᵥ p.1 + p.2)
      ((ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0).prod (centredGaussian (M.window M.s₀ ⊤))) (M.etaLaw ⊤ 0) :=
    ⟨(by fun_prop : Continuous fun p : M.Fld × M.Fld => 0 + M.window M.s₀ ⊤ *ᵥ p.1 + p.2).measurable, by rw [← hμ]; exact map_law M⟩
  obtain ⟨⟨u, W, hu, hW, huW⟩, hX, -, -, hΓ, -, -, hflux, -⟩ := slowPartForm M hM ⊤ 0 hb κ hκ (zeroWave M.N)
  have hUV := (FormDomain.hasFormGradient_coe huW).congr hu hW
  have hUm := hUV.choose
  have hYm : MemLp (M.fast ⊤ 0 κ (zeroWave M.N)) 2 (M.etaLaw ⊤ 0) := (gradientUnique M hM ⊤ 0 hb _ _ _ _ hX hX).2.1.sub hUm
  -- the function `F`
  let F : M.Fld → ℝ := fun φ => ∫ z, M.slow ⊤ 0 κ (zeroWave M.N) (0 + M.window M.s₀ ⊤ *ᵥ φ + z) ∂centredGaussian (M.window M.s₀ ⊤)
  have hF : Measurable F := by
    have h1 : StronglyMeasurable (M.slow ⊤ 0 κ (zeroWave M.N)) := Lp.stronglyMeasurable _
    have h2 : Measurable fun p : M.Fld × M.Fld => 0 + M.window M.s₀ ⊤ *ᵥ p.1 + p.2 := hτ.measurable
    exact ((h1.comp_measurable h2).integral_prod_right' (ν := centredGaussian (M.window M.s₀ ⊤))).measurable
  -- the mean of `X_{v₀}` is zero
  have hc : ∫ η, M.obs (zeroWave M.N) η ∂M.etaLaw ⊤ 0 = 0 := by
    rw [← integral_slice hτ ((ObsForm.memLp_obs hM hb (zeroWave M.N)).integrable one_le_two)]
    simp only [(mean_obs hM _).2]
    rw [← hμ]
    exact integral_pairing_zero hg0 _
  -- the first term
  have h1 : ∫ φ, (fieldPairing (zeroWave M.N) φ - F φ) ^ 2 ∂ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0 ≤ ∫ η, M.fast ⊤ 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw ⊤ 0 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (sq_mean_le hτ hYm)
    filter_upwards [ae_memLp_slice hτ hUm] with φ a3
    obtain ⟨i1, a5⟩ := mean_obs hM φ
    simp only [ObsModel.fast, ObsModel.centred, hc, sub_zero]
    rw [integral_sub i1 (a3.integrable one_le_two), a5]
  -- the second term
  have h2 := heatBathForm_mean_le hb0 hJ 0 hS (s := 1) (fun x => (window_diag_le hM x).trans hθ1) hτ hUV hF fun _ => rfl
  have e2 : ∫ η, ∑ x, (M.window M.s₀ ⊤ *ᵥ (WithLp.toLp 2 (M.θ⁻¹ • M.slowGrad ⊤ 0 κ (zeroWave M.N) η) : EuclideanSpace ℝ (TorusSite M.N)).ofLp) x ^ 2 ∂M.etaLaw ⊤ 0 =
      ∫ η, sqNorm (M.flux ⊤ 0 κ (zeroWave M.N) η) ∂M.etaLaw ⊤ 0 := by
    refine integral_congr_ae (.of_forall fun η => ?_)
    have e3 : M.window M.s₀ ⊤ *ᵥ (M.θ⁻¹ • M.slowGrad ⊤ 0 κ (zeroWave M.N) η) = M.flux ⊤ 0 κ (zeroWave M.N) η := by
      rw [← M.θ_smul_mobility hθ, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hθ, one_smul]
      rfl
    simp only [e3, sqNorm]
  rw [e2, mul_one] at h2
  set c := 4 * -M.lam * Real.exp (-M.lam / 2)
  have hc0 : 0 ≤ c := by positivity
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hflux hc0)
  have hE : 0 ≤ M.energy ⊤ 0 (M.slowGrad ⊤ 0 κ (zeroWave M.N)) (M.slowGrad ⊤ 0 κ (zeroWave M.N)) := (integral_nonneg fun η => Finset.sum_nonneg fun x _ => sq_nonneg _).trans hflux
  -- the variational formula
  have h4 : torusHeatBathResponse M.ε M.lam M.N κ (zeroWave M.N) ≤
      ∫ φ, (fieldPairing (zeroWave M.N) φ - F φ) ^ 2 ∂ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0 + κ⁻¹ * heatBathForm (ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0) F := by
    refine ciInf_le (f := fun F : {F : M.Fld → ℝ // Measurable F ∧ MemLp F 2 (ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0)} =>
      ∫ φ, (fieldPairing (zeroWave M.N) φ - F.1 φ) ^ 2 ∂ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0 + κ⁻¹ * heatBathForm (ferroLaw ⊤ (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0) F.1)
      ⟨0, ?_⟩ ⟨F, hF, HeatBath.memLp_law _ _ hb0 hF 2⟩
    rintro _ ⟨G, rfl⟩
    exact add_nonneg (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) (heatBathForm_nonneg hb0 hJ 0 G.2.1))
  refine h4.trans ?_
  rw [ObsModel.zeroResponse, hΓ, mul_add]
  refine add_le_add ?_ ?_
  · exact h1.trans (le_mul_of_one_le_left (integral_nonneg fun η => sq_nonneg _) (le_max_left _ _))
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)) (inv_nonneg.2 hκ.le)

theorem zeroResponse_nonneg (hM : M.IsAdmissible) {κ : ℝ} (hκ : 0 < κ) : 0 ≤ M.zeroResponse ⊤ κ := by
  obtain ⟨-, -, -, -, hΓ, -, -, hflux, -⟩ := slowPartForm M hM ⊤ 0 (isBase_top M) κ hκ (zeroWave M.N)
  rw [ObsModel.zeroResponse, hΓ]
  exact add_nonneg (integral_nonneg fun η => sq_nonneg _)
    (mul_nonneg (inv_nonneg.2 hκ.le) ((integral_nonneg fun η => Finset.sum_nonneg fun x _ => sq_nonneg _).trans hflux))

/-- **Lemma A.3(i)**, with the factor of the responses. -/
theorem heatBathLength_le (hM : M.IsAdmissible) (hg : M.g = ⊤) (hθ1 : M.θ ≤ 1) {κ : ℝ} (hκ : 0 < κ) :
    responseLength M.ε (fun κ' => torusHeatBathResponse M.ε M.lam M.N κ' (zeroWave M.N)) κ ≤ max 1 (4 * -M.lam * Real.exp (-M.lam / 2)) * M.length ⊤ κ := by
  have hα : 1 ≤ alphaExp M.ε := by unfold alphaExp; linarith [hM.ε_nonneg]
  have hα0 : 0 ≤ 1 / alphaExp M.ε := by positivity
  have hb0 : 0 < -M.lam := hM.param.2 hg
  have hJ : (torusMatrix M.N M.ε M.lam 0).IsSymm := (Correlation.isFerromagnetic_torusMatrix ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam).1
  have h0 : 0 ≤ torusHeatBathResponse M.ε M.lam M.N κ (zeroWave M.N) := Real.iInf_nonneg fun F =>
    add_nonneg (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) (heatBathForm_nonneg hb0 hJ 0 F.2.1))
  have h1 := heatBathResponse_le hM hg hθ1 hκ
  set c := max 1 (4 * -M.lam * Real.exp (-M.lam / 2))
  have hc : 1 ≤ c := le_max_left _ _
  have h2 := zeroResponse_nonneg hM hκ
  refine (Real.rpow_le_rpow h0 h1 hα0).trans ?_
  rw [Real.mul_rpow (by linarith) h2]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h2 _)
  have h3 : c ^ (1 / alphaExp M.ε) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc ((div_le_one (by linarith)).2 hα)
  rwa [Real.rpow_one] at h3

end Phi44Eps.Proofs.ToIsing
