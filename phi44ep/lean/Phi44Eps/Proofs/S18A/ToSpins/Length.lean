module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.Foundations.SpinEnergy.Calculus
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S18A.ToSpins.Transfer

/-!
# The length of the spins is at most that of the observation: Lemma 18.5(i)

Paper `paper/phi44eps.tex`, `l.exist.transfer` (line 7912), proof lines 7925–7937. The target is `observationToSpinsLength`. The base is `(∞,0)`: `η = D φ + ζ` with `D = D_{s₀} = θ Σ_∞`. Let `U` be the slow part of `X_{v₀}` and
`F(φ) = E[U(η) | φ]`. Then `∂F = Σ_∞ E[∇U | φ] = E[J | φ]` with the flux `J = Σ_∞ ∇U`, and `⟨v₀,φ⟩ - F = E[Y | φ]` with the fast part `Y`, since `Σ_∞ v₀ = v₀`. Jensen's inequality gives
`Γ_κ[v₀] ≤ 𝔼[Y²] + κ⁻¹ 𝔼[|J|²] ≤ 𝔼[Y²] + κ⁻¹ 𝒟(U) = ℓ_∞(κ)^α`. The mass and the side are arbitrary, and `ε = 0` is allowed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace ToSpins

variable {M : ObsModel}

theorem isBase_top (M : ObsModel) : M.IsBase ⊤ 0 := ⟨⟨ENNReal.zero_lt_top, fun _ => rfl⟩, ENNReal.ofReal_lt_top⟩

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

/-- **The response of the spins is at most that of the observation** (e.exist.ell, line 7933). -/
theorem spinResponse_le (hM : M.IsAdmissible) (hg : M.g < ⊤) {κ : ℝ} (hκ : 0 < κ) : torusSpinResponse M.ε M.g M.lam M.N κ (zeroWave M.N) ≤ M.zeroResponse ⊤ κ := by
  have hb := isBase_top M
  have hg0 := hM.param.1
  have hθ := (ObsForm.θ_pos hM).ne'
  have hP : IsProbabilityMeasure (torusLaw M.N M.ε M.g M.lam 0 0) := isProbabilityMeasure_ferroLaw hg0 _ _ _
  have hP' := ObsForm.isProbabilityMeasure_etaLaw hM ⊤ 0
  have hν := ObsEnergy.isGaussian_centredGaussian (M.window M.s₀ ⊤)
  have hS : (M.window M.s₀ ⊤).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt
  have hSt : (M.window M.s₀ ⊤)ᵀ = M.window M.s₀ ⊤ := by simpa using hS.isHermitian.eq
  have hτ : MeasurePreserving (fun p : M.Fld × M.Fld => 0 + M.window M.s₀ ⊤ *ᵥ p.1 + p.2) ((torusLaw M.N M.ε M.g M.lam 0 0).prod (centredGaussian (M.window M.s₀ ⊤))) (M.etaLaw ⊤ 0) :=
    ⟨(by fun_prop : Continuous fun p : M.Fld × M.Fld => 0 + M.window M.s₀ ⊤ *ᵥ p.1 + p.2).measurable, map_law M⟩
  obtain ⟨hU, hX, -, -, hΓ, -, hJi, hJ, -⟩ := slowPartForm M hM ⊤ 0 hb κ hκ (zeroWave M.N)
  -- the function `F` and its gradient
  obtain ⟨U', hU', e'⟩ := ObsForm.exists_etaLaw_eq_gibbsMeasure hM hb
  have hE := contDiff_spinEnergy M.g (-M.lam) (torusMatrix M.N M.ε M.lam 0) 0 (n := 2)
  have e : torusLaw M.N M.ε M.g M.lam 0 0 = gibbsMeasure _ := ferroLaw_eq_gibbsMeasure hg0 hg _ _ _
  obtain ⟨u, W, hu, hW, huW⟩ := hU
  obtain ⟨F, V, hFV, hF, hV⟩ := exists_transition hE hU' e e' hP hS.posSemidef (map_law M) huW
  refine (response_le_energy hE e hP (Variational.memLp_pairing hg0 _ _ _ _) hκ hFV).trans ?_
  have hUm : MemLp (M.slow ⊤ 0 κ (zeroWave M.N)) 2 (M.etaLaw ⊤ 0) := (Lp.memLp u).ae_eq hu
  have hYm : MemLp (M.fast ⊤ 0 κ (zeroWave M.N)) 2 (M.etaLaw ⊤ 0) := (gradientUnique M hM ⊤ 0 hb _ _ _ _ hX hX).2.1.sub hUm
  -- the mean of `X_{v₀}` is zero
  have hc : ∫ η, M.obs (zeroWave M.N) η ∂M.etaLaw ⊤ 0 = 0 := by
    have hXm := ObsForm.memLp_obs hM hb (zeroWave M.N)
    have h1 : AEStronglyMeasurable (M.obs (zeroWave M.N)) (((torusLaw M.N M.ε M.g M.lam 0 0).prod (centredGaussian (M.window M.s₀ ⊤))).map fun p => 0 + M.window M.s₀ ⊤ *ᵥ p.1 + p.2) := by
      rw [map_law]
      exact hXm.aestronglyMeasurable
    rw [← map_law, integral_map hτ.measurable.aemeasurable h1]
    refine (integral_prod _ ((hXm.comp_measurePreserving hτ).integrable one_le_two)).trans ?_
    exact (integral_congr_ae (.of_forall fun φ => (mean_obs hM φ).2)).trans (integral_pairing_zero hg0 _)
  -- the first term
  have h1 : ∫ φ, (fieldPairing (zeroWave M.N) φ - F φ) ^ 2 ∂torusLaw M.N M.ε M.g M.lam 0 0 ≤ ∫ η, M.fast ⊤ 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw ⊤ 0 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (sq_mean_le hτ hYm).2
    filter_upwards [hF, ae_ae_of_ae hτ hu, ae_memLp_slice hτ hUm] with φ a1 a2 a3
    have a4 : ∫ z, u (0 + M.window M.s₀ ⊤ *ᵥ φ + z) ∂centredGaussian (M.window M.s₀ ⊤) = ∫ z, M.slow ⊤ 0 κ (zeroWave M.N) (0 + M.window M.s₀ ⊤ *ᵥ φ + z) ∂centredGaussian (M.window M.s₀ ⊤) :=
      integral_congr_ae a2
    obtain ⟨i1, a5⟩ := mean_obs hM φ
    simp only [ObsModel.fast, ObsModel.centred, hc, sub_zero]
    rw [a1, a4, integral_sub i1 (a3.integrable one_le_two), a5]
  -- the second term
  have hflux (x : TorusSite M.N) : MemLp (fun η => M.flux ⊤ 0 κ (zeroWave M.N) η x) 2 (M.etaLaw ⊤ 0) := by
    have h2 (y : TorusSite M.N) : MemLp (fun η => (W η).ofLp y) 2 (M.etaLaw ⊤ 0) := (Lp.memLp W).eval_piLp y
    have h3 : MemLp (fun η => ∑ y, M.window M.s₀ ⊤ x y * (W η).ofLp y) 2 (M.etaLaw ⊤ 0) := memLp_finsetSum _ fun y _ => (h2 y).const_mul _
    refine h3.ae_eq ?_
    filter_upwards [hW] with η a1
    rw [a1, ObsModel.flux, ← M.θ_smul_mobility hθ]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ => by field_simp
  have hVx (x : TorusSite M.N) : ∀ᵐ φ ∂torusLaw M.N M.ε M.g M.lam 0 0, (V φ).ofLp x = ∫ z, M.flux ⊤ 0 κ (zeroWave M.N) (0 + M.window M.s₀ ⊤ *ᵥ φ + z) x ∂centredGaussian (M.window M.s₀ ⊤) := by
    have h2 (y : TorusSite M.N) : MemLp (fun η => (W η).ofLp y) 2 (M.etaLaw ⊤ 0) := (Lp.memLp W).eval_piLp y
    filter_upwards [hV, ae_ae_of_ae hτ hW, ae_all_iff.2 fun y => ae_memLp_slice hτ (h2 y)] with φ a1 a2 a3
    rw [a1, hSt]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun y _ => ((a3 y).integrable one_le_two).const_mul _]
    refine integral_congr_ae ?_
    filter_upwards [a2] with z a4
    rw [ObsModel.flux]
    simp only [Matrix.mulVec, dotProduct] at a4 ⊢
    rw [a4]
    simp only [← M.θ_smul_mobility hθ, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ => by field_simp
  have h2 : ∫ φ, ∑ x, (V φ).ofLp x ^ 2 ∂torusLaw M.N M.ε M.g M.lam 0 0 ≤ M.energy ⊤ 0 (M.slowGrad ⊤ 0 κ (zeroWave M.N)) (M.slowGrad ⊤ 0 κ (zeroWave M.N)) := by
    refine le_trans ?_ hJ
    have a1 : ∫ φ, ∑ x, (V φ).ofLp x ^ 2 ∂torusLaw M.N M.ε M.g M.lam 0 0 =
        ∫ φ, ∑ x, (∫ z, M.flux ⊤ 0 κ (zeroWave M.N) (0 + M.window M.s₀ ⊤ *ᵥ φ + z) x ∂centredGaussian (M.window M.s₀ ⊤)) ^ 2 ∂torusLaw M.N M.ε M.g M.lam 0 0 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 hVx] with φ a2
      simp only [a2]
    rw [a1, integral_finsetSum _ fun x _ => (sq_mean_le hτ (hflux x)).1]
    simp only [sqNorm]
    rw [integral_finsetSum _ fun x _ => (hflux x).integrable_sq]
    exact Finset.sum_le_sum fun x _ => (sq_mean_le hτ (hflux x)).2
  rw [ObsModel.zeroResponse, hΓ]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hκ.le))

end ToSpins

open ToSpins

/-- **Lemma 18.5(i), From the observation to the spins** (`Phi44Eps.ObservationToSpins.partLength.Stmt`, line 7912). -/
theorem observationToSpinsLength : Phi44Eps.ObservationToSpins.partLength.Stmt := by
  intro M hM hg κ hκ
  have hα : 0 ≤ 1 / alphaExp M.ε := one_div_nonneg.2 (by unfold alphaExp; linarith [hM.ε_nonneg])
  have h0 : 0 ≤ torusSpinResponse M.ε M.g M.lam M.N κ (zeroWave M.N) := Real.iInf_nonneg fun F =>
    add_nonneg (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) (integral_nonneg fun φ => Finset.sum_nonneg fun x _ => sq_nonneg _))
  exact Real.rpow_le_rpow h0 (spinResponse_le hM hg hκ) hα

end Phi44Eps.Proofs
