module

public import SigmaModel.Proofs.FieldLimit.Coupling.GradientNorm
public import SigmaModel.Proofs.FieldLimit.Coupling.Bracket
import all SigmaModel.Proofs.FieldLimit.Coupling.ConditionalBracket
public import SigmaModel.Proofs.FieldLimit.Resolvent.Bracket
import all SigmaModel.Proofs.FieldLimit.Coupling.GradientNorm

/-! # Gram estimates in the tangent gradient frame, L8165–L8223. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace SigmaModel.FieldCouplingProof

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The scaled tangent derivative array has precisely the Gram matrix used by
the field-value covariance estimate. -/
theorem fieldGamma_eq_inner (F G : (ι → Amb n) → Amb n)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (q : Config ι n) (θ : ℝ) (hθ : 0 ≤ θ) (i j : Fin n) :
    fieldGamma θ F G q i j =
      inner ℝ (Real.sqrt θ • realGradientArray (fun w => F w i) q)
        (Real.sqrt θ • realGradientArray (fun w => G w j) q) := by
  have hder (H : (ι → Amb n) → Amb n) (hH : Differentiable ℝ H) (k : Fin n) :
      fderiv ℝ (fun w => H w k) (ambient q) =
        (EuclideanSpace.proj k).comp (fderiv ℝ H (ambient q)) :=
    (((EuclideanSpace.proj k : Amb n →L[ℝ] ℝ).hasFDerivAt).comp (ambient q)
      (hH (ambient q)).hasFDerivAt).fderiv
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
    Real.sq_sqrt hθ, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [fieldGamma, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    mobJacobian, Matrix.of_apply, realGradientArray, WithLp.ofLp_toLp, dotProduct,
    star_trivial, hder F hF, hder G hG, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem continuous_realGradientArray [DecidableEq ι] {F : (ι → Amb n) → ℝ}
    (hF : ContDiff ℝ 1 F) : Continuous (realGradientArray F) := by
  unfold realGradientArray
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro ij
  have hq : Continuous (ambient : Config ι n → (ι → Amb n)) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  have hframe : Continuous (fun q : Config ι n => FormCalc.frame q ij) := by
    unfold FormCalc.frame FormCalc.ambFrame tang
    apply continuous_pi
    intro x
    by_cases hx : x = ij.1
    · subst x
      simp only [Pi.single_eq_same]
      have hp : Continuous (fun q : Config ι n => ambient q ij.1) :=
        (continuous_apply ij.1).comp hq
      have hip : Continuous (fun q : Config ι n => inner ℝ (ambient q ij.1) (basisVec ij.2)) :=
        hp.inner continuous_const
      exact continuous_const.sub (hip.smul hp)
    · simp [Pi.single, hx]
      exact continuous_const
  exact ((hF.continuous_fderiv (by norm_num)).comp hq).clm_apply hframe

theorem realGradientArray_memLp [DecidableEq ι] (μ : Measure (Config ι n))
    [IsFiniteMeasure μ] (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ 1 F) (θ : ℝ) :
    MemLp (Real.sqrt θ • realGradientArray F) 2 μ :=
  ((continuous_realGradientArray hF).const_smul (Real.sqrt θ)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The Frobenius norm convention in the field-value estimate agrees with
the Hilbert–Schmidt convention of the completion theorem. -/
theorem matrix_norm_completionHS {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ = Bg.completionHS M := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Bg.completionHS]

theorem matrix_entry_le_HS {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ‖M i j‖ ≤ Bg.completionHS M := by
  rw [← norm_completionPack]
  exact PiLp.norm_apply_le (completionPack M) (i, j)

/-- The diagonal Gram control bounds the original scaled tangent gradient
in L², with no dependence on the dimension of its microscopic array. -/
theorem gradient_norm_of_diag {Ω κ : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype κ]
    (A : Ω → EuclideanSpace ℝ κ) (hA : Measurable A)
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (hM : Measurable M)
    (v : Ω → Amb n) (hv : Measurable v) (hvnorm : ∀ᵐ q ∂μ, ‖v q‖ ≤ 1)
    (i : Fin n) (I C : ℝ) (hI : 0 ≤ I) (hC : 0 ≤ C)
    (hdiag : ∀ q, M q i i = ‖A q‖ ^ 2)
    (he : eLpNorm (fun q => Bg.completionHS (M q - I • mobProjection (v q))) 1 μ ≤
      ENNReal.ofReal C) :
    eLpNorm A 2 μ ≤ ENNReal.ofReal (Real.sqrt (I + C)) := by
  let e := fun q => M q - I • mobProjection (v q)
  have hemeas : Measurable e := by
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [e, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    apply ((Matrix.measurable_iff.mp hM) i j).sub
    simp only [mobProjection, Matrix.sub_apply, Matrix.vecMulVec_apply]
    fun_prop
  let b := fun q => I * mobProjection (v q) i i
  have hb : Measurable b := by
    simp only [b, mobProjection, Matrix.sub_apply, Matrix.vecMulVec_apply]
    fun_prop
  have hbLp : eLpNorm b 1 μ ≤ ENNReal.ofReal I := by
    have hle : ∀ᵐ q ∂μ, ‖b q‖ ≤ ‖I‖ := by
      filter_upwards [hvnorm] with q hq
      have hcoord := (PiLp.norm_apply_le (v q) i).trans hq
      have hnonneg : 0 ≤ mobProjection (v q) i i := by
        simp only [mobProjection, Matrix.sub_apply, Matrix.one_apply, ite_true,
          Matrix.vecMulVec_apply]
        rw [Real.norm_eq_abs] at hcoord
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) hcoord 2, sq_abs (v q i)]
      change ‖I * mobProjection (v q) i i‖ ≤ ‖I‖
      rw [norm_mul, Real.norm_of_nonneg hnonneg]
      apply mul_le_of_le_one_right (norm_nonneg _)
      simp only [mobProjection, Matrix.sub_apply, Matrix.one_apply, ite_true,
        Matrix.vecMulVec_apply]
      nlinarith only [sq_nonneg (v q i)]
    calc
      _ ≤ eLpNorm (fun _ : Ω => I) 1 μ := eLpNorm_mono_ae hb.aestronglyMeasurable hle
      _ = _ := by
        have hμ : μ ≠ 0 := by
          intro h
          have hm := measure_univ (μ := μ)
          rw [h] at hm
          simp at hm
        rw [eLpNorm_const I one_ne_zero hμ]
        simp [← ofReal_norm, Real.norm_of_nonneg hI]
  have hsum : (fun q => ‖A q‖ ^ 2) = (fun q => e q i i) + b := by
    funext q
    simp only [e, b, Pi.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hdiag q]
    ring
  have hs : eLpNorm (fun q => ‖A q‖ ^ 2) 1 μ ≤ ENNReal.ofReal (I + C) := by
    rw [hsum, add_comm I C, ENNReal.ofReal_add hC hI]
    have hentry : eLpNorm (fun q => e q i i) 1 μ ≤ ENNReal.ofReal C := by
      apply le_trans ?_ he
      apply eLpNorm_mono_ae ((Matrix.measurable_iff.mp hemeas) i i).aestronglyMeasurable
      exact ae_of_all _ fun q => (matrix_entry_le_HS (e q) i i).trans_eq
        (Real.norm_of_nonneg (show 0 ≤ Bg.completionHS (e q) from Real.sqrt_nonneg _)).symm
    exact (eLpNorm_add_le le_rfl).trans (add_le_add hentry hbLp)
  have hh := eLpNorm_norm_rpow (μ := μ) (p := 1) A hA.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2)
  rw [one_mul, ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat] at hh
  simp only [Real.rpow_two] at hh
  rw [hh, ← Real.sq_sqrt (add_nonneg hI hC),
    ENNReal.ofReal_pow (Real.sqrt_nonneg _) ] at hs
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simpa only [ENNReal.rpow_ofNat] using hs

/-- A bound on each matrix-entry L¹ error bounds the mean Hilbert–Schmidt
error by the number of entries times that bound. -/
theorem mean_HS_le_entries {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (M : Ω → Matrix (Fin d) (Fin d) ℝ) (hM : Measurable M)
    (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ i j, eLpNorm (fun o => M o i j) 1 μ ≤ ENNReal.ofReal D) :
    (∫ o, Bg.completionHS (M o) ∂μ) ≤ (d : ℝ) ^ 2 * D := by
  have hi (i j : Fin d) : Integrable (fun o => M o i j) μ :=
    memLp_one_iff_integrable.mp (memLp_iff.mpr ((h i j).trans_lt ENNReal.ofReal_lt_top))
  have hentry (i j : Fin d) : (∫ o, ‖M o i j‖ ∂μ) ≤ D := by
    apply (ENNReal.ofReal_le_ofReal_iff hD).mp
    rw [ofReal_integral_norm_eq_lintegral_enorm (hi i j),
      ← eLpNorm_one_eq_lintegral_enorm (hi i j).aestronglyMeasurable]
    exact h i j
  have hp (o : Ω) : Bg.completionHS (M o) ≤ ∑ ij : Fin d × Fin d, ‖M o ij.1 ij.2‖ := by
    unfold Bg.completionHS
    rw [← Fintype.sum_prod_type (fun ij : Fin d × Fin d => M o ij.1 ij.2 ^ 2)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
    have he := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun ij : Fin d × Fin d => ‖M o ij.1 ij.2‖)
      (fun _ _ => norm_nonneg _)
    simpa only [Real.norm_eq_abs, sq_abs] using he
  have hsum : Integrable (fun o => ∑ ij : Fin d × Fin d, ‖M o ij.1 ij.2‖) μ :=
    integrable_finsetSum _ fun ij _ => (hi ij.1 ij.2).norm
  have hm : Integrable (fun o => Bg.completionHS (M o)) μ := by
    apply hsum.mono' ((completionHS_measurable d).comp hM).aestronglyMeasurable
    exact ae_of_all _ fun o => by
      change ‖Bg.completionHS (M o)‖ ≤ _
      rw [Real.norm_of_nonneg (show 0 ≤ Bg.completionHS (M o) from Real.sqrt_nonneg _)]
      exact hp o
  calc
    _ ≤ ∫ o, ∑ ij : Fin d × Fin d, ‖M o ij.1 ij.2‖ ∂μ :=
      integral_mono hm hsum hp
    _ = ∑ ij : Fin d × Fin d, ∫ o, ‖M o ij.1 ij.2‖ ∂μ :=
      integral_finsetSum _ fun ij _ => (hi ij.1 ij.2).norm
    _ ≤ ∑ _ij : Fin d × Fin d, D := Finset.sum_le_sum fun ij _ => hentry ij.1 ij.2
    _ = _ := by simp [nsmul_eq_mul, pow_two]

/-- Per-coordinate Gram perturbation for the smooth backward tests. -/
theorem strong_bracket_entry {Ω κ : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype κ]
    (F F' G G' : Ω → EuclideanSpace ℝ κ)
    (hF : MemLp F 2 μ) (hF' : MemLp F' 2 μ) (hG : MemLp G 2 μ) (hG' : MemLp G' 2 μ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFF : eLpNorm (F - F') 2 μ ≤ ENNReal.ofReal A)
    (hGG : eLpNorm (G - G') 2 μ ≤ ENNReal.ofReal A)
    (hF₀ : eLpNorm F' 2 μ ≤ ENNReal.ofReal B)
    (hG₀ : eLpNorm G' 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun q => inner ℝ (F q) (G q) - inner ℝ (F' q) (G' q)) 1 μ ≤
      ENNReal.ofReal (A * (B + A) + B * A) := by
  have hG₁ : eLpNorm G 2 μ ≤ ENNReal.ofReal (B + A) := by
    have he : G = G' + (G - G') := by abel
    rw [he, ENNReal.ofReal_add hB hA]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hG₀ hGG)
  apply (FieldStrongBracket.proof Ω μ κ F F' G G' hF hF' hG hG').trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB]
  gcongr

end SigmaModel.FieldCouplingProof
