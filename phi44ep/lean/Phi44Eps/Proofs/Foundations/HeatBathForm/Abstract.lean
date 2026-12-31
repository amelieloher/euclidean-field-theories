module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The resolvent and the semigroup of a bounded positive operator

Paper `paper/phi44eps.tex`, lines 9383–9386. For a bounded positive operator `A` on a real Hilbert space, the solution `F` of `F + κ⁻¹ A F = f` minimises
`‖f - G‖² + κ⁻¹ ⟨G, A G⟩`, the minimum is `⟨f, f - F⟩`, and `⟨f, f - F⟩ = ∫₀^∞ κ e^{-κt} ⟨f, (1 - e^{-tA}) f⟩ dt`.
-/

public section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace Phi44Eps.Proofs.HeatBathForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H}

/-- The resolvent equation has a solution. -/
theorem exists_resolvent (hA : A.IsPositive) {κ : ℝ} (hκ : 0 < κ) (f : H) : ∃ F, F + κ⁻¹ • A F = f := by
  have hu : IsUnit (1 + κ⁻¹ • A : H →L[ℝ] H) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := 1) one_pos fun x => ?_
    have h1 : 0 ≤ ⟪A x, x⟫_ℝ := hA.inner_nonneg_left x
    have h2 : ⟪(1 + κ⁻¹ • A : H →L[ℝ] H) x, x⟫_ℝ = ‖x‖ ^ 2 + κ⁻¹ * ⟪A x, x⟫_ℝ := by
      simp [inner_add_left, inner_smul_left]
    rw [h2, NNReal.coe_one, mul_one, Real.norm_eq_abs]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hκ.le) h1)) (le_abs_self _)
  obtain ⟨B, hB⟩ := hu.exists_right_inv
  refine ⟨B f, ?_⟩
  have h := congrArg (fun T : H →L[ℝ] H => T f) hB
  simpa using h

omit [CompleteSpace H] in
/-- The functional at `G` exceeds its value at the resolvent by a positive quadratic form. -/
theorem functional_eq (hA : A.IsPositive) {κ : ℝ} {f F : H} (hF : F + κ⁻¹ • A F = f) (G : H) :
    ‖f - G‖ ^ 2 + κ⁻¹ * ⟪G, A G⟫_ℝ = ⟪f, f - F⟫_ℝ + (‖G - F‖ ^ 2 + κ⁻¹ * ⟪G - F, A (G - F)⟫_ℝ) := by
  have h1 : ⟪F, A G⟫_ℝ = ⟪G, A F⟫_ℝ := by rw [← hA.inner_left_eq_inner_right, real_inner_comm]
  have h2 : ⟪f, F⟫_ℝ = ⟪F, F⟫_ℝ + κ⁻¹ * ⟪F, A F⟫_ℝ := by
    rw [real_inner_comm, ← hF, inner_add_right, inner_smul_right]
  have h3 : ⟪f, G⟫_ℝ = ⟪G, F⟫_ℝ + κ⁻¹ * ⟪G, A F⟫_ℝ := by
    rw [real_inner_comm, ← hF, inner_add_right, inner_smul_right]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, map_sub]
  simp only [inner_sub_left, inner_sub_right]
  rw [h1, real_inner_comm f G, real_inner_comm G F, h2, h3]
  ring

omit [CompleteSpace H] in
/-- The value at the resolvent. -/
theorem functional_resolvent (hA : A.IsPositive) {κ : ℝ} {f F : H} (hF : F + κ⁻¹ • A F = f) : ‖f - F‖ ^ 2 + κ⁻¹ * ⟪F, A F⟫_ℝ = ⟪f, f - F⟫_ℝ := by
  simpa using functional_eq hA hF F

omit [CompleteSpace H] in
/-- The minimum. -/
theorem le_functional (hA : A.IsPositive) {κ : ℝ} (hκ : 0 < κ) {f F : H} (hF : F + κ⁻¹ • A F = f) (G : H) : ⟪f, f - F⟫_ℝ ≤ ‖f - G‖ ^ 2 + κ⁻¹ * ⟪G, A G⟫_ℝ := by
  rw [functional_eq hA hF G]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) (hA.inner_nonneg_right _)))

private theorem hasDerivAt_semigroup (g : H) (t : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • -A) g) (-(NormedSpace.exp (t • -A) (A g))) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t).clm_apply (hasDerivAt_const t g)
  simpa using h

private theorem hasDerivAt_semigroup' (g : H) (t : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • -A) g) (-(A (NormedSpace.exp (t • -A) g))) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t).clm_apply (hasDerivAt_const t g)
  simpa using h

/-- The semigroup is a contraction. -/
theorem norm_semigroup_le (hA : A.IsPositive) (g : H) {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp (t • -A) g‖ ≤ ‖g‖ := by
  have hd (s : ℝ) := (hasDerivAt_semigroup' (A := A) g s).norm_sq
  have ha : Antitone fun s : ℝ => ‖NormedSpace.exp (s • -A) g‖ ^ 2 := by
    refine antitone_of_hasDerivAt_nonpos hd fun s => ?_
    rw [inner_neg_right]
    have := hA.inner_nonneg_right (NormedSpace.exp (s • -A) g)
    simp only [Pi.zero_apply]
    linarith
  have h := ha ht
  simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **The resolvent is the Laplace transform of the semigroup** (line 9383). -/
theorem integral_semigroup (hA : A.IsPositive) {κ : ℝ} (hκ : 0 < κ) {f F : H} (hF : F + κ⁻¹ • A F = f) :
    IntegrableOn (fun t => κ * Real.exp (-κ * t) * ⟪f, f - NormedSpace.exp (t • -A) f⟫_ℝ) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * ⟪f, f - NormedSpace.exp (t • -A) f⟫_ℝ = ⟪f, f - F⟫_ℝ := by
  let P : ℝ → H → H := fun t g => NormedSpace.exp (t • -A) g
  have hc (g : H) : Continuous fun t => P t g := continuous_iff_continuousAt.2 fun t => (hasDerivAt_semigroup g t).continuousAt
  have he : IntegrableOn (fun t : ℝ => Real.exp (-κ * t)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 hκ
  have hi : IntegrableOn (fun t => κ * Real.exp (-κ * t) * ⟪f, f - P t f⟫_ℝ) (Ioi 0) := by
    refine Integrable.mono' (he.const_mul (κ * (‖f‖ * (2 * ‖f‖)))) (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have h1 : ‖f - P t f‖ ≤ 2 * ‖f‖ := (norm_sub_le _ _).trans (by linarith [norm_semigroup_le hA f (le_of_lt ht)])
    have h2 : |⟪f, f - P t f⟫_ℝ| ≤ ‖f‖ * (2 * ‖f‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hκ (Real.exp_pos _))]
    calc κ * Real.exp (-κ * t) * |⟪f, f - P t f⟫_ℝ| ≤ κ * Real.exp (-κ * t) * (‖f‖ * (2 * ‖f‖)) :=
          mul_le_mul_of_nonneg_left h2 (mul_pos hκ (Real.exp_pos _)).le
      _ = _ := by ring
  refine ⟨hi, ?_⟩
  let g : ℝ → ℝ := fun t => Real.exp (-κ * t) * ⟪f, P t F - f⟫_ℝ
  have hd (t : ℝ) : HasDerivAt g (κ * Real.exp (-κ * t) * ⟪f, f - P t f⟫_ℝ) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-κ * s)) (Real.exp (-κ * t) * -κ) t := by
      simpa using ((hasDerivAt_id t).const_mul (-κ)).exp
    have h2 := (hasDerivAt_const t f).inner ℝ ((hasDerivAt_semigroup (A := A) F t).sub_const f)
    have h3 := h1.mul h2
    have h4 : P t f = P t F + κ⁻¹ • P t (A F) := by
      simp only [P]
      rw [← map_smul, ← map_add, hF]
    refine h3.congr_deriv ?_
    rw [h4]
    simp only [P, inner_sub_right, inner_add_right, inner_neg_right, inner_zero_left, inner_smul_right]
    field_simp
    ring
  have ht : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-κ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))
    have h2 := h1.mul_const (‖f‖ * (‖F‖ + ‖f‖))
    rw [zero_mul] at h2
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ?_) h2
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (Real.exp_pos _).le
    exact (norm_sub_le _ _).trans (by linarith [norm_semigroup_le hA F ht])
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi ht]
  simp [g, P, inner_sub_right]

end Phi44Eps.Proofs.HeatBathForm
