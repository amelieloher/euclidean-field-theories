module

public import Phi44.Proofs.P1.OU.CellTestIntegrability
public import Phi44.Proofs.P1.OU.CriticalMarginalMoments

/-!
# First-moment errors of critical cell tests

At fixed law the mean absolute value of a tested difference is
bounded by the square root of the uniform Green energy estimate.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44.Proofs

/-- The uniform scalar bound on the Green energy of a test with
given supremum and L¹ norms. -/
@[expose] public noncomputable def ouGreenTestBound (A M d : ℝ) : ℝ :=
  (A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * M) * M

/-- The bound is nonnegative and increases with the L¹ bound. -/
public theorem ou_green_test_bound_mono {A M N d : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hMN : M ≤ N) :
    0 ≤ ouGreenTestBound A M d ∧ ouGreenTestBound A M d ≤ ouGreenTestBound A N d := by
  have hD : 0 ≤ d ^ 2 * ouTestGreenUnit := mul_nonneg (sq_nonneg _) ou_testGreenUnit_nonneg
  have h₀ : 0 ≤ A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * M :=
    add_nonneg (mul_nonneg hA hD) (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hM)
  exact ⟨mul_nonneg h₀ hM, mul_le_mul
    (add_le_add_right (mul_le_mul_of_nonneg_left hMN (inv_nonneg.mpr (sq_nonneg _))) _) hMN hM
    (h₀.trans (add_le_add_right (mul_le_mul_of_nonneg_left hMN (inv_nonneg.mpr (sq_nonneg _))) _))⟩

/-- A tested linear statistic of a one-time critical marginal is
integrable and satisfies the uniform first-moment Green bound. -/
public theorem ou_critical_cell_mean (hCrit : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ g ∈ Ioo 0 g₀,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Field},
      HasLaw X (criticalLaw g) P → ∀ {R : ℝ}, 0 < R →
        ∀ (f : Space → ℝ), Integrable f →
        ∀ (A : ℝ), 0 ≤ A → (∀ᵐ y ∂volume, |f y| ≤ A) →
        ∀ d > (0 : ℝ),
        let W := fun w => ∫ y, f y * (R * X w (floorSite R y))
        (∀ᵐ w ∂P, Integrable (fun y => f y * (R * X w (floorSite R y)))) ∧
        Integrable W P ∧ (∫ w, |W w| ∂P) ≤ Real.sqrt (B * ouGreenTestBound A (∫ y, |f y|) d) := by
  obtain ⟨d, hd, B, hB, hVar⟩ := ou_general_cell_second_moment hCrit
  obtain ⟨e, he, hMom⟩ := ou_critical_spin_second_moment hCrit
  refine ⟨min d e, lt_min hd he, B, hB, ?_⟩
  intro g hg Ω _ P _ X hX R hR f hf A hA hSup r hr W
  have hM (x : Site) : (∫⁻ w, ‖X w x‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (latticeGreen 0) := by
    rw [hX.lintegral_comp (f := fun z => ‖z x‖ₑ ^ 2) ((measurable_pi_apply x).enorm.pow_const 2).aemeasurable]
    exact hMom g ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩ x
  have hFirst (x : Site) := ou_first_moment_of_second
    ((measurable_pi_apply x).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable ENNReal.ofReal_lt_top (hM x)
  have hI := ou_cell_test_integrable_ae hX.aemeasurable R f hf hFirst
  have hVar' := hVar g ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩ hX hR f hf A hA hSup r hr hI
  obtain ⟨hi, hle⟩ := ou_first_moment_of_second (ou_cell_test_aestronglyMeasurable hX.aemeasurable R f hI)
    ENNReal.ofReal_lt_top hVar'
  refine ⟨hI, hi, hle.trans_eq ?_⟩
  have hM₀ : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ => abs_nonneg _
  have hC : 0 ≤ B * ouGreenTestBound A (∫ y, |f y|) r :=
    mul_nonneg hB.le (ou_green_test_bound_mono hA hM₀ le_rfl).1
  have he : B * (A * (r ^ 2 * ouTestGreenUnit) + (r ^ 2)⁻¹ * ∫ v, |f v|) * (∫ u, |f u|) =
      B * ouGreenTestBound A (∫ y, |f y|) r := by
    unfold ouGreenTestBound
    ring
  rw [he]
  rw [ENNReal.ofReal_rpow_of_nonneg hC (by positivity), ENNReal.toReal_ofReal (by positivity),
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

end Phi44.Proofs
