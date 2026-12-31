module

public import Phi44.Proofs.S12.Metric.MeanFormStep
public import Phi44.Proofs.S12.Metric.MeanEntryStep
public import Phi44.Proofs.S12.Metric.MeanPositive
public import Phi44.Statements.S12.TransferMeanSquare
import Phi44.Proofs.S7.Convex.Laplacian

/-!
# The induction invariant in Lemma 12.2

The three bounds in (e.Qhyp), paper lines 3930–3937, are
recorded on the form at a single level. The additive mean errors
accumulate in the final form prefactor.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Entrywise expectation of the transported matrix. -/
@[expose] public noncomputable def metric_mean_form (μ : Measure (TorusField N))
    (Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ) :
    Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y => ∫ φ, Q φ x y ∂μ

/-- The state of (e.Qhyp), where `a` is the accumulated squared
coupling from the initial level up to the preceding step. -/
public structure TransferInduction (μ : Measure (TorusField N))
    (Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (b r C g a : ℝ) : Prop where
  integrable : ∀ x y, Integrable (fun φ => Q φ x y) μ
  mean_decay : ∀ x y, |metric_mean_form μ Q x y| ≤ C * exp (-(r / 4) * torusDist x y)
  partial_bound : ∀ φ u x y, |sitePartial u (fun w => Q w x y) φ| ≤
    C ^ 2 * g * envGrowth r 1 ![u, x, y] (fun w => φ w / 2)
  form_bound : FormLE (metric_mean_form μ Q)
    ((1 + C ^ 3 * a) • (1 + b • (-laplacian N)))

/-- The initial form is the identity with no accumulated error. -/
public theorem metric_induction_base (μ : Measure (TorusField N)) [IsProbabilityMeasure μ]
    {b r C g : ℝ} (hb : 0 ≤ b) (hC : 1 ≤ C) (hg : 0 ≤ g) :
    TransferInduction μ (fun _ => 1) b r C g 0 := by
  have hm : metric_mean_form μ (fun _ => 1) = 1 := by
    ext x y
    simp only [metric_mean_form, Matrix.of_apply, integral_const, probReal_univ, one_smul]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨fun _ _ => integrable_const _, ?_, ?_, ?_⟩
  · intro x y
    rw [hm, one_apply]
    by_cases h : x = y
    · subst y
      simpa only [ite_true, abs_one, coercive_dist_self, mul_zero, exp_zero, mul_one] using hC
    · simp only [ite_eq_right h, abs_zero]
      exact mul_nonneg hC₀ (exp_nonneg _)
  · intro φ u x y
    rw [sitePartial, fderiv_fun_const]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    apply mul_nonneg (mul_nonneg (sq_nonneg _) hg)
    simp only [envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  · rw [hm]
    intro v
    have hl : 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v) := by
      rw [convex_laplacian_energy]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    simp only [mul_zero, add_zero, one_smul, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, one_mulVec]
    exact le_add_of_nonneg_right (mul_nonneg hb hl)

/-- The form and entry estimates propagate once the one-step derivative,
mean error and fast preliminary decay are supplied. Applying the mean
form bound first allows interpolation to the induction prefactor. -/
public theorem metric_induction_step {b : ℕ} [NeZero b] {r C g g' a B F : ℝ}
    (hb : 1 ≤ (b : ℝ)) (hC : 1 ≤ C) (ha : 0 ≤ a) (hB : 0 ≤ B) (hB' : 2 * B ≤ b)
    (hF : 0 ≤ F) (hFC : F * (2 * (1 + 16 * (b : ℝ))) ≤ C)
    (hSum : 1 + C ^ 3 * (a + g ^ 2) ≤ 2)
    (μ : Measure (TorusField (b * N))) (μ' : Measure (TorusField N))
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (Q' : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hOld : TransferInduction μ Q b r C g a)
    (hJ : FormLE (((b : ℝ) ^ 2)⁻¹ • (Jᵀ * J)) (1 + B • (-laplacian N)))
    (hJL : FormLE (Jᵀ * (-laplacian (b * N)) * J) (B • (-laplacian N)))
    (hNewInt : ∀ x y, Integrable (fun φ => Q' φ x y) μ')
    (hPos : ∀ φ, (Q' φ).IsSymm ∧ FormLE 0 (Q' φ))
    (hDer : ∀ φ u x y, |sitePartial u (fun w => Q' w x y) φ| ≤
      C ^ 2 * g' * envGrowth r 1 ![u, x, y] (fun w => φ w / 2))
    (hMean : FormLE (metric_mean_form μ' Q' - ((b : ℝ) ^ 2)⁻¹ • (Jᵀ * metric_mean_form μ Q * J))
      ((C ^ 3 * g ^ 2) • 1))
    (hDecay : ∀ x y, |metric_mean_form μ' Q' x y| ≤ F * C * exp (-(r / 2) * torusDist x y)) :
    TransferInduction μ' Q' b r C g' (a + g ^ 2) := by
  have hC₀ := zero_le_one.trans hC
  have hA : 0 ≤ 1 + C ^ 3 * a := by positivity
  have hE : 0 ≤ C ^ 3 * g ^ 2 := by positivity
  have hP := metric_mean_form_step hb hB hB' hA hE J (metric_mean_form μ Q)
    (metric_mean_form μ' Q') hJ hJL hOld.form_bound hMean
  have he : 1 + C ^ 3 * a + C ^ 3 * g ^ 2 = 1 + C ^ 3 * (a + g ^ 2) := by ring
  rw [he] at hP
  obtain ⟨hsymm, hpos⟩ := metric_mean_form_positive Q' hNewInt hPos
  have hMass : F * ((1 + C ^ 3 * (a + g ^ 2)) * (1 + 16 * (b : ℝ))) ≤ C :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSum (by positivity)) hF).trans hFC
  exact ⟨hNewInt, metric_mean_form_decay (metric_mean_form μ' Q') hsymm hpos
    (by positivity) (by positivity) hC₀ hP hMass hDecay, hDer, hP⟩

end Phi44.Proofs
