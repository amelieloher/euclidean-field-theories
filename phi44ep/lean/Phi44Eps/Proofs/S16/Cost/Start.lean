module

public import Phi44Eps.Statements.S16.Cost
import Phi44Eps.Proofs.Foundations.BrascampLieb.Main
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.S16.Cost.Forms
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S16.Slopes.Length

/-!
# The absolute start of the cost (Proposition 16.8(i))

Paper `paper/phi44eps.tex`, `p.obs.start`(i), lines 6485–6514. The target is `costStart`. The law of `η` given `h_{4s₀}` is `e^{-U}` with `∂²U = (θΣ)⁻¹ - G_{s₀}(η)`, `Σ = Σ_{4s₀}`. The norm of `G_{s₀}(η)` is at most
`χ_{s₀}`, and that of `θΣ` at most `θ(1-4^{-α})`. As `θχ_{s₀} ≤ 1 + Cḡ` and `4^{-α} ≥ 0.108`, `∂²U ≥ (1/10)(θΣ)⁻¹`, and the inequality of Brascamp and Lieb gives the bound of the variance. With e.obs.smoothx it bounds
the cost.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace CostBounds

open MobilityBounds

variable {M : ObsModel}

/-- `4^{-α} ≥ 0.108` for `α ≤ 8/5` (line 6510). -/
private theorem four_rpow (hM : M.IsAdmissible) : (0.108 : ℝ) ≤ (1 / 4 : ℝ) ^ M.α := by
  have h1 : M.α ≤ 8 / 5 := by
    change (3 + M.ε) / 2 ≤ 8 / 5
    linarith [hM.ε_le]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1)
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ (8 / 5 : ℝ)), ← Real.rpow_mul (by norm_num), show (8 / 5 * ((5 : ℕ) : ℝ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- The form of `G_{s₀}(η)` is at most `(θχ_{s₀})(1-4^{-α})` times that of `(θΣ_{4s₀})⁻¹` (line 6505). -/
private theorem cov_form_le (hM : M.IsAdmissible) (η v : M.Fld) :
    v ⬝ᵥ (M.covAt (.ofReal M.s₀) η *ᵥ v) ≤ M.θ * M.chi (.ofReal M.s₀) * (1 - (1 / 4 : ℝ) ^ M.α) * (v ⬝ᵥ ((M.θ • M.mobility (.ofReal (4 * M.s₀)))⁻¹ *ᵥ v)) := by
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have hχ := SmoothGrad.chi_nonneg hM h0
  have hlt : ENNReal.ofReal M.s₀ < .ofReal (4 * M.s₀) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨hS, -, -, hS0, hSs⟩ := obsMobilityKernel M hM _ hlt
  set S := M.mobility (.ofReal (4 * M.s₀)) with hSdef
  set q : ℝ := 1 - (1 / 4 : ℝ) ^ M.α with hq
  have hsum : ∑ z, |S z 0| ≤ q := by
    rw [Finset.sum_congr rfl fun z _ => abs_of_nonneg (hS0 z), hSs, ENNReal.toReal_ofReal (by linarith), show M.s₀ / (4 * M.s₀) = 1 / 4 by field_simp]
  have hSle : S ≤ q • (1 : M.Mat) := (isConv_mobility M _).le_smul_one hS.isHermitian hsum
  have hu := ObsLaws.isUnit_det hS
  -- `1 ≤ q Σ⁻¹`
  have h1 : v ⬝ᵥ v ≤ q * (v ⬝ᵥ (S⁻¹ *ᵥ v)) := by
    have c1 : Commute (q • (1 : M.Mat) - S) S⁻¹ := (((Commute.one_left S⁻¹).smul_left q)).sub_left (ObsLaws.commute_inv hu (Commute.refl S)).symm
    have h2 := (ObsLaws.posSemidef_mul_of_commute (Matrix.le_iff.1 hSle) hS.inv.posSemidef c1).dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      smul_eq_mul, sub_nonneg] at h2
    exact h2
  have h3 : (M.θ • S)⁻¹ = M.θ⁻¹ • S⁻¹ := by
    have h4 := ObsLaws.inv_smul_smul hu (inv_ne_zero hθ.ne')
    rwa [inv_inv] at h4
  rw [h3, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  calc _ ≤ M.chi (.ofReal M.s₀) * (v ⬝ᵥ v) := CostBounds.covAt_form_le hM h0 η v
    _ ≤ M.chi (.ofReal M.s₀) * (q * (v ⬝ᵥ (S⁻¹ *ᵥ v))) := mul_le_mul_of_nonneg_left h1 hχ
    _ = _ := by field_simp

/-- **The inequality of Brascamp and Lieb** at the length `4s₀` (line 6511). -/
theorem variance_start (hM : M.IsAdmissible) (hχ : M.θ * M.chi (.ofReal M.s₀) ≤ 1.008) (h : M.Fld) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient (.ofReal (4 * M.s₀)) h F V) :
    Var[F; M.etaLaw (.ofReal (4 * M.s₀)) h] ≤ 10 * M.θ⁻¹ * M.energy (.ofReal (4 * M.s₀)) h V V := by
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < 4 * M.s₀ by linarith) h
  have hA := MeanDeriv.posDef_mobility hM hb
  have hW : M.window M.s₀ (.ofReal (4 * M.s₀)) = M.θ • M.mobility (.ofReal (4 * M.s₀)) := (M.θ_smul_mobility hθ.ne' _).symm
  obtain ⟨-, -, hU, -, hlaw, hk⟩ := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam _ h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hb.lt
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal (4 * M.s₀)) h
  change M.etaLaw _ h = _ at hlaw
  set A := M.θ • M.mobility (.ofReal (4 * M.s₀)) with hAdef
  set U := Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ (.ofReal (4 * M.s₀)) h
  have hB : ((1 / 10 : ℝ) • A⁻¹).PosDef := hA.inv.smul (by norm_num)
  have hH : HessianBoundedBelow ((1 / 10 : ℝ) • A⁻¹) U := fun η => by
    have e : spinHessian U η = A⁻¹ - M.covAt (.ofReal M.s₀) η := by
      rw [(hk η).2.1, ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal h0]
      change (M.window M.s₀ _)⁻¹ - _ = _
      rw [hW]
      rfl
    have hsymm : (M.covAt (.ofReal M.s₀) η).IsHermitian := by
      ext x y
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact covariance_comm _ _
    rw [e]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hA.inv.isHermitian.sub hsymm).sub hB.isHermitian) fun v => ?_
    have h1 := cov_form_le hM η v
    have h2 := hA.inv.posSemidef.dotProduct_mulVec_nonneg v
    rw [star_trivial] at h2 ⊢
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← hAdef] at h1
    have h3 : M.θ * M.chi (.ofReal M.s₀) * (1 - (1 / 4 : ℝ) ^ M.α) ≤ 0.9 := by
      have h4 := four_rpow hM
      have h5 : 0 ≤ 1 - (1 / 4 : ℝ) ^ M.α := sub_nonneg.2 (Real.rpow_le_one (by norm_num) (by norm_num) (ObsSlopes.α_pos hM).le)
      calc _ ≤ 1.008 * (1 - (1 / 4 : ℝ) ^ M.α) := mul_le_mul_of_nonneg_right hχ h5
        _ ≤ 1.008 * (1 - 0.108) := by linarith
        _ ≤ 0.9 := by norm_num
    have h6 := h1.trans (mul_le_mul_of_nonneg_right h3 h2)
    linarith
  obtain ⟨f, W, hf, hWV, hfW⟩ := hF
  rw [← variance_congr hf]
  have hBinv : ((1 / 10 : ℝ) • A⁻¹)⁻¹ = (10 : ℝ) • A := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ (ObsLaws.isUnit_det hA)]
    norm_num
  have key : ∀ μ : Measure M.Fld, μ = gibbsMeasure U → IsProbabilityMeasure μ → ∀ (f : Lp ℝ 2 μ) (W : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 μ), InFormDomain μ f W →
      Var[f; μ] ≤ ∫ η, (W η).ofLp ⬝ᵥ (((1 / 10 : ℝ) • A⁻¹)⁻¹ *ᵥ (W η).ofLp) ∂μ := by
    rintro μ rfl hμ f W hfW
    exact (brascampLieb _ U _ hB hU.contDiff hH hμ).2 f W hfW
  refine (key _ hlaw hP f W hfW).trans_eq ?_
  rw [ObsModel.energy, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hWV] with η hη
  rw [hη, hBinv, hAdef]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp

end CostBounds

open CostBounds

/-- **Proposition 16.8(i), Absolute start** (`Phi44Eps.CostStart.Stmt`, line 6485). -/
theorem costStart : Phi44Eps.CostStart.Stmt := by
  obtain ⟨_, _, A, hA, hd⟩ := SmoothGrad.exists_d_inv_bounds
  refine costSettings_of obsMass smoothGradientBound.1 obsMass fun K c₁ C B _ _ _ hC hB _ => ⟨10 * A * B, by positivity, 0.008 / C, by positivity, ?_⟩
  intro M gbar Rmax Rstar εstar hM _ hg hset hmass hgrad _
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have hvar (h : M.Fld) (F : M.Fld → ℝ) (V : M.Fld → M.Fld) (hF : M.HasGradient (.ofReal (4 * M.s₀)) h F V) := variance_start hM (by
    have h1 := (abs_le.1 (hmass M.s₀ le_rfl (by linarith [hset.lt_Rmax])).1).2
    have h2 : C * gbar ≤ 0.008 := by rwa [le_div_iff₀' hC] at hg
    change M.d M.s₀ * M.chi (.ofReal M.s₀) ≤ _
    linarith) h hF
  refine ⟨hvar, iSup₂_le fun h u => iSup_le fun hu => ?_⟩
  set r := 4 * M.s₀ with hr
  have hr0 : 0 < r := by linarith
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < r by linarith) h
  have hrα : 0 < r ^ M.α := Real.rpow_pos_of_pos hr0 _
  have hrr : r ^ (2 * M.α) = r ^ M.α * r ^ M.α := by rw [two_mul, Real.rpow_add hr0]
  have hN := M.sizeNormSq_pos hr0.le h hu
  refine ENNReal.div_le_of_le_mul (iSup₂_le fun F V => iSup₂_le fun hF hV => ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hV).2 ?_)
  have hF2 := CostDual.memLp_of_hasGradient hM hb hF
  have h1 := (hgrad r h (by linarith) hset.lt_Rmax.le (fun p => F p.2) (MeanDeriv.memLp_comp_snd hF2)).1
  have e1 : Var[fun p : M.Fld × M.Fld => F p.2; M.fieldEtaLaw (.ofReal r) h] = Var[F; M.etaLaw (.ofReal r) h] := by
    have h2 := hF2.aestronglyMeasurable.aemeasurable
    rw [← MeanDeriv.map_snd_fieldEtaLaw] at h2 ⊢
    exact (variance_map h2 measurable_snd.aemeasurable).symm
  rw [((meanDerivative M hM r h (by linarith)).2.1 F hF2).2.2.1, e1] at h1
  have h3 : M.θ⁻¹ ≤ A * r ^ M.α := SmoothGrad.inv_θ_le hA (fun R hR => (hd M hM R hR).2) hM (by linarith)
  have h4 : sqNorm u ≤ M.sizeNormSq r h u := Finset.sum_le_sum fun x _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_obsSize hr0.le x h)
  have h5 : 0 ≤ sqNorm (M.smooth r *ᵥ M.meanGrad (.ofReal r) F h) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [SmoothGrad.smooth_dotProduct]
  calc _ ≤ sqNorm u * sqNorm (M.smooth r *ᵥ M.meanGrad (.ofReal r) F h) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ M.sizeNormSq r h u * (B * r ^ M.α * (10 * (A * r ^ M.α) * M.energy (.ofReal r) h V V)) := by
        refine mul_le_mul h4 (h1.trans (mul_le_mul_of_nonneg_left ((hvar h F V hF).trans ?_) (by positivity))) h5 hN.le
        gcongr
    _ = _ := by rw [hrr]; ring

end Phi44Eps.Proofs
