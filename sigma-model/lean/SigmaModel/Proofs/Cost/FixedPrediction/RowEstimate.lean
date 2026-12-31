module

public import SigmaModel.Proofs.Cost.FixedPrediction.ActionNorm
public import SigmaModel.Statements.Cost.Fixed

/-! Cancellation of the mass-one prediction row and its fixed-spin moment
estimate (L4965–L4970). -/

public section

open MeasureTheory
open scoped ENNReal Matrix
open Classical

namespace SigmaModel.CostFixedPrediction

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

/-- Joint continuity of the matrix action. -/
theorem continuous_matrix_action :
    Continuous (fun z : Matrix (Fin n) (Fin n) ℝ × Amb n => Matrix.toEuclideanLin z.1 z.2) := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Amb n →L[ℝ] Amb n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let L := L₀.toLinearMap.toContinuousLinearMap
  exact (L.continuous.comp continuous_fst).clm_apply continuous_snd

/-- The same chord majorant that gives the moment bound also gives membership in L^q. -/
theorem fixed_action_memLp {q : ℝ} (hq : 0 < q)
    (F : Ω → Matrix (Fin n) (Fin n) ℝ) (u v : Ω → Amb n)
    (hFm : Measurable F) (hum : Measurable u)
    (hvan : ∀ ω, Matrix.toEuclideanLin (F ω) (v ω) = 0)
    (hF : MemLp (fun ω => Real.sqrt (soNormSq (F ω))) (ENNReal.ofReal (2 * q)) μ)
    (huv : MemLp (fun ω => u ω - v ω) (ENNReal.ofReal (2 * q)) μ) :
    MemLp (fun ω => Matrix.toEuclideanLin (F ω) (u ω)) (ENNReal.ofReal q) μ := by
  have ⟨hm, _⟩ := Bg.LpTools.memLp_mul_and_lpNorm_le hq
    (by positivity : 0 < 2 * q) (by positivity : 0 < 2 * q)
    (by field_simp; ring) hF huv.norm
  refine (hm.const_smul (Real.sqrt 2)).mono
    (continuous_matrix_action.measurable.comp (hFm.prodMk hum)).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  have he : Matrix.toEuclideanLin (F ω) (u ω - v ω) =
      Matrix.toEuclideanLin (F ω) (u ω) := by rw [map_sub, hvan, sub_zero]
  rw [← he]
  refine (matrix_action_le (F ω) (u ω - v ω)).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  ring_nf
  exact le_rfl

/-- In a mass-one row, only terms joining distinct labels contribute to
the horizontal action. The two endpoint chord norms can use a common bound. -/
theorem prediction_row_lp {I K : Type} [Fintype I] [DecidableEq K]
    {q : ℝ} (hq : 1 ≤ q) (E : I → K) (y₀ : I) (P : I → ℝ)
    (hmass : ∑ y, P y = 1) (F : K → Ω → Matrix (Fin n) (Fin n) ℝ)
    (u : Ω → Amb n) (v : K → Ω → Amb n) (hum : Measurable u)
    (hFm : ∀ D, Measurable (F D))
    (hvan : ∀ D ω, Matrix.toEuclideanLin (F D ω) (v D ω) = 0)
    (hF : ∀ D, MemLp (fun ω => Real.sqrt (soNormSq (F D ω))) (ENNReal.ofReal (2*q)) μ)
    (c : I → ℝ)
    (hmem : ∀ y, MemLp (u - v (E y)) (ENNReal.ofReal (2*q)) μ)
    (hchord : ∀ y, lpNorm (u - v (E y₀)) (ENNReal.ofReal (2*q)) μ ≤ c y ∧
      lpNorm (u - v (E y)) (ENNReal.ofReal (2*q)) μ ≤ c y) :
    let a := fun D => lpNorm (fun ω => Real.sqrt (soNormSq (F D ω)))
      (ENNReal.ofReal (2*q)) μ
    lpNorm (fun ω => Matrix.toEuclideanLin
      (F (E y₀) ω - ∑ y, P y • F (E y) ω) (u ω)) (ENNReal.ofReal q) μ ≤
      Real.sqrt 2 * ∑ y, |P y| * c y *
        (if E y₀ ≠ E y then a (E y₀) + a (E y) else 0) := by
  intro a
  let A := fun D ω => Matrix.toEuclideanLin (F D ω) (u ω)
  have hq' : 0 < q := by linarith
  have hq₁ : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hAm (y : I) : MemLp (A (E y)) (ENNReal.ofReal q) μ :=
    fixed_action_memLp hq' (F (E y)) u (v (E y)) (hFm _) hum (hvan _) (hF _) (hmem y)
  have hAb (y : I) : lpNorm (A (E y)) (ENNReal.ofReal q) μ ≤
      Real.sqrt 2 * a (E y) * lpNorm (u - v (E y)) (ENNReal.ofReal (2*q)) μ :=
    fixed_action_lp hq' (F (E y)) u (v (E y)) (hvan _) (hF _) (hmem y)
  let term := fun y => P y • (A (E y₀) - A (E y))
  have he : (fun ω => Matrix.toEuclideanLin
      (F (E y₀) ω - ∑ y, P y • F (E y) ω) (u ω)) = ∑ y, term y := by
    funext ω
    simp only [term, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, A,
      map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hmass, one_smul]
  rw [he]
  refine (lpNorm_sum_le (fun y _ => ((hAm y₀).sub (hAm y)).const_smul _) hq₁).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases h : E y₀ = E y
  · simp [h]
  · rw [ite_eq_left h, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
    calc
      _ ≤ |P y| * (lpNorm (A (E y₀)) (ENNReal.ofReal q) μ +
          lpNorm (A (E y)) (ENNReal.ofReal q) μ) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact lpNorm_sub_le (hAm y₀) hq₁
      _ ≤ |P y| * (Real.sqrt 2 * a (E y₀) * c y + Real.sqrt 2 * a (E y) * c y) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact add_le_add ((hAb y₀).trans (mul_le_mul_of_nonneg_left (hchord y).1
          (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)))
          ((hAb y).trans (mul_le_mul_of_nonneg_left (hchord y).2
            (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)))
      _ = _ := by ring

end SigmaModel.CostFixedPrediction
