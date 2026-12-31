module

public import SigmaModel.Proofs.FormCalc.Additive.Dual
public import SigmaModel.Proofs.Bg.Laws.Tower.Separated

/-!
# Centered residuals under independent regional laws (L5635–L5644)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.FormCalc.Additive

section Independent

variable {I : Type*} [Fintype I] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    (ν : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (ν i)]
    (P : Ω → ∀ i, A i) (hP : MeasurePreserving P μ (Measure.pi ν))

include hP in
/-- Coordinate maps of a finite probability product preserve the marginal laws. -/
theorem marginal_preserving (i : I) :
    MeasurePreserving (fun q => P q i) μ (ν i) := by
  classical
  have h : MeasurePreserving (Function.eval i) (Measure.pi ν) (ν i) := by
    refine ⟨measurable_pi_apply i, ?_⟩
    simp [Measure.pi_map_eval]
  exact h.comp hP

/-- Pulling back a centered family of scalar L² functions from independent coordinates preserves
orthogonality. -/
theorem independent_inner_zero (f : ∀ i, Lp ℂ 2 (ν i))
    (hf : ∀ i, ∫ q, conj (f i q) ∂ν i = 0)
    (i j : I) (hij : i ≠ j) :
    ⟪Lp.compMeasurePreserving (fun q => P q i) (marginal_preserving ν P hP i) (f i),
      Lp.compMeasurePreserving (fun q => P q j) (marginal_preserving ν P hP j) (f j)⟫_ℂ = 0 := by
  let hI := marginal_preserving ν P hP i
  let hJ := marginal_preserving ν P hP j
  rw [L2.inner_def]
  calc
    _ = ∫ q, conj (f i (P q i)) * f j (P q j) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving (f i) hI,
        Lp.coeFn_compMeasurePreserving (f j) hJ] with q hi hj
      rw [hi, hj]
      simp [Function.comp_apply, RCLike.inner_apply, mul_comm]
    _ = ∫ q : (k : I) → A k, conj (f i (q i)) * f j (q j) ∂Measure.pi ν := by
      rw [← hP.map_eq]
      symm
      have hm : Measurable (fun q : (k : I) → A k => conj (f i (q i)) * f j (q j)) :=
        (Complex.continuous_conj.measurable.comp
          ((Lp.stronglyMeasurable (f i)).measurable.comp (measurable_pi_apply i))).mul
          ((Lp.stronglyMeasurable (f j)).measurable.comp (measurable_pi_apply j))
      exact integral_map hP.measurable.aemeasurable hm.aestronglyMeasurable
    _ = 0 := by
      have h := iIndepFun_pi (μ := ν) (X := fun k => f k)
        (fun k => (Lp.stronglyMeasurable (f k)).measurable.aemeasurable)
      have hi := (h.indepFun hij).comp Complex.continuous_conj.measurable measurable_id
      have hmul := hi.integral_mul_eq_mul_integral
        ((Complex.continuous_conj.measurable.comp
          ((Lp.stronglyMeasurable (f i)).measurable.comp
            (measurable_pi_apply i))).aestronglyMeasurable)
        (((Lp.stronglyMeasurable (f j)).measurable.comp
          (measurable_pi_apply j)).aestronglyMeasurable)
      change (∫ q, conj (f i (q i)) * f j (q j) ∂Measure.pi ν) = _ at hmul
      rw [hmul]
      change (∫ q : (k : I) → A k, conj (f i (q i)) ∂Measure.pi ν) * _ = 0
      classical
      have hm : (Measure.pi ν).map (Function.eval i) = ν i := by
        simp [Measure.pi_map_eval]
      have he : (∫ q : (k : I) → A k, conj (f i (q i)) ∂Measure.pi ν) = 0 := by
        let g : A i → ℂ := fun q => conj (f i q)
        have hg : AEStronglyMeasurable g ((Measure.pi ν).map (Function.eval i)) :=
          (Complex.continuous_conj.measurable.comp
            (Lp.stronglyMeasurable (f i)).measurable).aestronglyMeasurable
        calc
          _ = ∫ q, g q ∂(Measure.pi ν).map (Function.eval i) :=
            (integral_map (measurable_pi_apply i).aemeasurable hg).symm
          _ = ∫ q, g q ∂ν i := congrArg (fun m => ∫ q, g q ∂m) hm
          _ = 0 := hf i
      rw [he, zero_mul]

end Independent

section Hilbert

variable {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

private theorem norm_sum_sq (g : I → E) (hg : ∀ i j, i ≠ j → ⟪g i, g j⟫_ℂ = 0) :
    ‖∑ i, g i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
  classical
  have h : ⟪∑ i, g i, ∑ j, g j⟫_ℂ = ∑ i, ⟪g i, g i⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    exact Finset.sum_eq_single i (fun j _ hij => hg i j hij.symm) (by simp)
  simp only [inner_self_eq_norm_sq_to_K] at h
  change (((‖∑ i, g i‖ : ℝ) : ℂ) ^ 2) =
    ∑ i, ((‖g i‖ : ℝ) : ℂ) ^ 2 at h
  exact_mod_cast h

/-- Completing the square for finitely many orthogonal scalar residuals. -/
theorem orthogonal_dual_le (g : I → E) (hg : ∀ i j, i ≠ j → ⟪g i, g j⟫_ℂ = 0)
    (H : E) {z : ℝ} (hz : 0 < z) :
    ∑ i, (2 * (⟪g i, H⟫_ℂ).re - z⁻¹ * ‖g i‖ ^ 2) ≤ z * ‖H‖ ^ 2 := by
  let b := ∑ i, g i
  have hs : ‖b‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := norm_sum_sq g hg
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hs]
  have he : (∑ i, (⟪g i, H⟫_ℂ).re) = (⟪b, H⟫_ℂ).re := by
    rw [show b = ∑ i, g i from rfl, sum_inner]
    exact (map_sum Complex.reCLM _ _).symm
  rw [he]
  have hn := sq_nonneg ‖b - (z : ℂ) • H‖
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_of_nonneg hz.le,
    mul_pow, inner_smul_right] at hn
  change 0 ≤ ‖b‖ ^ 2 - 2 * ((z : ℂ) * ⟪b, H⟫_ℂ).re +
    z ^ 2 * ‖H‖ ^ 2 at hn
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hn
  apply (le_of_mul_le_mul_left ?_ hz)
  field_simp [hz.ne']
  linarith

end Hilbert

end SigmaModel.FormCalc.Additive
