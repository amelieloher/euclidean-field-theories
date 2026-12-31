module

public import SigmaModel.Statements.Bg.Sphere.Uniform

/-! # SphereIsotropyTrace (L3796–3802, L5385). -/

public section

open MeasureTheory

namespace SigmaModel.Bg

private theorem coordMulIntegrable {n : ℕ} {μ : Measure (Amb n)}
    (h : Integrable (fun q => ‖q‖ ^ 2) μ) (i j : Fin n) :
    Integrable (fun q => q i * q j) μ := by
  refine h.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · exact (show Continuous (fun q : Amb n => q i * q j) by fun_prop).aestronglyMeasurable
  · rw [norm_mul, pow_two]
    exact mul_le_mul (PiLp.norm_apply_le q i) (PiLp.norm_apply_le q j)
      (norm_nonneg _) (norm_nonneg _)

private theorem diagonalEqual {n : ℕ} {μ : Measure (Amb n)}
    (h : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving g μ μ) (i j : Fin n) :
    (∫ q, q j * q j ∂μ) = ∫ q, q i * q i ∂μ := by
  let g : Amb n ≃ₗᵢ[ℝ] Amb n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hg (q : Amb n) : g q i = q j := by
    change q ((Equiv.swap i j).symm i) = q j
    simp
  simpa only [hg] using
    (h g).integral_comp g.toMeasurableEquiv.measurableEmbedding (fun q => q i * q i)

private theorem offDiagonalZero {n : ℕ} {μ : Measure (Amb n)}
    (h : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving g μ μ) {i j : Fin n}
    (hij : i ≠ j) : (∫ q, q i * q j ∂μ) = 0 := by
  let signs (k : Fin n) : ℝ ≃ₗᵢ[ℝ] ℝ :=
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let g : Amb n ≃ₗᵢ[ℝ] Amb n := LinearIsometryEquiv.piLpCongrRight 2 signs
  have hi (q : Amb n) : g q i = -q i := by change signs i (q i) = _; simp [signs]
  have hj (q : Amb n) : g q j = q j := by change signs j (q j) = _; simp [signs, Ne.symm hij]
  have he := (h g).integral_comp g.toMeasurableEquiv.measurableEmbedding (fun q => q i * q j)
  simp only [hi, hj, neg_mul, integral_neg] at he
  linarith

theorem SphereIsotropyTrace.proof : SphereIsotropyTrace.Stmt := by
  intro n μ hμ h i j
  refine ⟨coordMulIntegrable hμ i j, ?_⟩
  split_ifs with hij
  · subst j
    have htrace : (∫ q, ‖q‖ ^ 2 ∂μ) = (n : ℝ) * ∫ q, q i * q i ∂μ := by
      simp_rw [EuclideanSpace.real_norm_sq_eq, pow_two]
      rw [integral_finsetSum _ (fun j _ => coordMulIntegrable hμ j j)]
      simp [diagonalEqual h i]
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
    rw [htrace, mul_comm, mul_div_cancel_right₀ _ hn]
  · exact offDiagonalZero h hij

end SigmaModel.Bg
