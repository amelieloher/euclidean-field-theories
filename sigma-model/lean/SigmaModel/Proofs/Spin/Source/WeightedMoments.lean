module

public import SigmaModel.Statements.Spin.Pairings
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Absolute moments of weighted polynomial coefficients
L3489. One coordinate moment at each site controls the absolute expectation
of an ordered monomial, including repeated coordinates, and hence of an
absolutely weighted finite sum of monomials.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

private theorem product_le_sum_powers {m : ℕ} (hm : 0 < m)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∏ i, a i) ≤ ∑ i, a i ^ m := by
  have hn : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ a hn
  calc
    _ ≤ ∏ _i : Fin m, a j := Finset.prod_le_prod₀ (fun i _ => ha i) hmax
    _ = a j ^ m := by simp
    _ ≤ _ := Finset.single_le_sum (fun i _ => pow_nonneg (ha i) _) hj

/-- Absolute monomial moments follow from per-coordinate moments of the same degree.
The weights may depend on the coordinate and are strictly positive. -/
theorem weighted_monomial_moment {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m : ℕ} (hm : 0 < m) (z : Ω → I → ℝ)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (K : ℝ)
    (hz : ∀ i, AEStronglyMeasurable (fun t => z t i) μ)
    (hi : ∀ i, Integrable (fun t => |z t i / w i| ^ m) μ)
    (hK : ∀ i, (∫ t, |z t i / w i| ^ m ∂μ) ≤ K)
    (v : Fin m → I) :
    Integrable (fun t => ∏ i, z t (v i)) μ ∧
      (∫ t, |∏ i, z t (v i)| ∂μ) ≤ m * K * ∏ i, w (v i) := by
  let R := ∏ i, w (v i)
  let F := fun t => ∏ i, z t (v i)
  let G := fun t => R * ∑ i : Fin m, |z t (v i) / w (v i)| ^ m
  have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => (hw (v i)).le
  have hG : Integrable G μ := (integrable_finsetSum _ fun i _ => hi (v i)).const_mul R
  have hFmeas : AEStronglyMeasurable F μ := by
    rw [show F = ∏ i : Fin m, fun t => z t (v i) from by
      funext t
      change (∏ i : Fin m, z t (v i)) = (∏ i : Fin m, fun t => z t (v i)) t
      rw [Finset.prod_apply]]
    exact Finset.aestronglyMeasurable_prod Finset.univ (fun i _ => hz (v i))
  have hpoint (t : Ω) : |F t| ≤ G t := by
    have H := product_le_sum_powers hm (fun i => |z t (v i) / w (v i)|) (fun _ => abs_nonneg _)
    have h := mul_le_mul_of_nonneg_left H hR
    refine (show |F t| ≤ ∏ i, |z t (v i)| from by
      simpa only [F, Real.norm_eq_abs] using Finset.norm_prod_le Finset.univ
        (fun i => z t (v i))).trans ?_
    refine le_trans ?_ h
    apply le_of_eq
    simp only [R, ← Finset.prod_mul_distrib, abs_div, abs_of_pos (hw _)]
    apply Finset.prod_congr rfl
    intro i _
    field_simp [(hw (v i)).ne']
  refine ⟨hG.mono' hFmeas (ae_of_all μ fun t => by
    simpa only [Real.norm_eq_abs] using hpoint t), ?_⟩
  have hFi := hG.mono' hFmeas (ae_of_all μ fun t => by
    simpa only [Real.norm_eq_abs] using hpoint t)
  calc
    _ ≤ ∫ t, G t ∂μ := integral_mono hFi.abs hG hpoint
    _ = R * ∑ i : Fin m, ∫ t, |z t (v i) / w (v i)| ^ m ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi (v i))]
    _ ≤ R * ∑ _i : Fin m, K :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hK (v i)) hR
    _ = _ := by simp [R]; ring

/-- The weighted coefficient sum controls the first absolute moment of the polynomial. -/
theorem weighted_polynomial_moment {Ω : Type*} {I : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) {m : ℕ} (hm : 0 < m) (z : Ω → I → ℝ)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (K : ℝ)
    (hz : ∀ i, AEStronglyMeasurable (fun t => z t i) μ)
    (hi : ∀ i, Integrable (fun t => |z t i / w i| ^ m) μ)
    (hK : ∀ i, (∫ t, |z t i / w i| ^ m ∂μ) ≤ K)
    (A : (Fin m → I) → ℝ) :
    Integrable (fun t => spinWickEval A (z t)) μ ∧
      (∫ t, |spinWickEval A (z t)| ∂μ) ≤
        m * K * ∑ v, |A v| * ∏ i, w (v i) := by
  have H := weighted_monomial_moment μ hm z w hw K hz hi hK
  have hf : Integrable (fun t => spinWickEval A (z t)) μ :=
    integrable_finsetSum _ fun v _ => ((H v).1).const_mul _
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ t, ∑ v, |A v| * |∏ i, z t (v i)| ∂μ := by
      apply integral_mono hf.abs
        (integrable_finsetSum _ fun v _ => ((H v).1.abs).const_mul _)
      intro t
      simp only [spinWickEval, ← abs_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v, |A v| * ∫ t, |∏ i, z t (v i)| ∂μ := by
      rw [integral_finsetSum _ (fun v _ => ((H v).1.abs).const_mul _)]
      simp_rw [integral_const_mul]
    _ ≤ ∑ v, |A v| * (m * K * ∏ i, w (v i)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (H v).2 (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; congr 1; ext v; ring

end SigmaModel.SpinSource
