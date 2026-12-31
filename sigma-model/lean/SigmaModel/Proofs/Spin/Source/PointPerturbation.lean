module

public import SigmaModel.Proofs.Spin.Source.DerivativeExpansion

/-!
# Combining the source mean and derivative budgets
L3483–L3500. After subtracting the pole harmonic, the leading order
is one for the tensor and two for its longitudinal projection.
Each connected insertion contributes two additional noise powers,
and the normalized density and differentiated density remainder
have the same sufficient powers.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- The integrated, free-law estimates for one component of the source.
The same data serve the mean and the derivative under the tilted law. -/
structure SourceMeanBudget {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (W s : X → ℝ) (f df u du : X → E)
    (T T' : E) (g M C : ℝ) (r : ℕ) : Prop where
  fInt : Integrable f μ
  dfInt : Integrable df μ
  uInt : Integrable u μ
  duInt : Integrable du μ
  sInt : Integrable s μ
  sfInt : Integrable (fun z => s z • f z) μ
  suInt : Integrable (fun z => s z • u z) μ
  fMoment : (∫ z, ‖f z‖ ∂μ) ≤ C * g ^ r * M ^ 6
  dfMoment : (∫ z, ‖df z‖ ∂μ) ≤ C * g ^ r * M ^ 6
  fHigher : (∫ z, ‖f z - u z‖ ∂μ) ≤ C * g ^ (r + 1) * M ^ 6
  dfHigher : (∫ z, ‖du z - df z‖ ∂μ) ≤ C * g ^ (r + 1) * M ^ 6
  base : ‖(∫ z, f z ∂μ) - T‖ ≤ C * g ^ (r + 2) * M ^ 6
  baseDeriv : ‖(∫ z, df z ∂μ) - T'‖ ≤ C * g ^ (r + 2) * M ^ 6
  insert : ‖∫ z, (W z - ∫ y, W y ∂μ) • u z ∂μ‖ ≤ C * g ^ (r + 2) * M ^ 6
  insertDeriv : ‖∫ z, (W z - ∫ y, W y ∂μ) • du z ∂μ‖ ≤ C * g ^ (r + 2) * M ^ 6
  insertScore : ‖∫ z, (s z - ∫ y, s y ∂μ) • u z ∂μ‖ ≤ C * g ^ (r + 2) * M ^ 6

/-- The uniform mean and translation derivative satisfy the same source
bound, once the free Gaussian coefficient estimates have been established. -/
theorem source_mean_of_budget {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (W s : X → ℝ) (hW : Measurable W)
    (f df u du : X → E) (T T' : E) {g M C : ℝ} (r : ℕ)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hWb : ∀ z, |W z| ≤ g) (hsb : ∀ z, |s z| ≤ g)
    (hdata : SourceMeanBudget μ W s f df u du T T' g M C r) :
    let ν := μ.tilted (fun z => -W z)
    ‖(∫ z, f z ∂ν) - T‖ ≤ 22 * C * g ^ (r + 2) * M ^ 6 ∧
      ‖((∫ z, df z ∂ν) -
        ((∫ z, s z • f z ∂ν) - (∫ z, s z ∂ν) • (∫ z, f z ∂ν))) - T'‖ ≤
        485 * C * g ^ (r + 2) * M ^ 6 := by
  intro ν
  have hdiff : (∫ z, ‖u z - f z‖ ∂μ) ≤ C * g ^ (r + 1) * M ^ 6 := by
    simp_rw [norm_sub_rev (u _) (f _)]
    exact hdata.fHigher
  have H := tilted_mean_of_bounds μ W hW hg' hWb f u hdata.fInt hdata.uInt T
    _ _ hdata.base hdata.insert
  have Hd := tilted_derivative_of_bounds μ W s hW hg hg' hg hWb hsb
    hdata.sInt f df u du hdata.fInt hdata.dfInt hdata.uInt hdata.duInt hdata.sfInt
    hdata.suInt T' _ _ _ hdata.baseDeriv hdata.insertDeriv hdata.insertScore
  constructor
  · refine H.trans ((add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hdata.fMoment (by positivity)))
      (mul_le_mul_of_nonneg_left hdiff (by positivity))).trans_eq ?_)
    simp only [pow_succ]
    ring
  · refine Hd.trans ((add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hdata.dfMoment (by positivity)))
      (mul_le_mul_of_nonneg_left hdata.dfHigher (by positivity)))
      (mul_le_mul_of_nonneg_left hdata.fMoment (by positivity)))
      (mul_le_mul_of_nonneg_left hdata.fHigher (by positivity))).trans_eq ?_)
    simp only [pow_succ]
    ring

end SigmaModel.SpinSource

