module

public import KPZ.Proofs.Foundations.BridgeTail.Level
import KPZ.Proofs.Common.TorusNorm

/-!
# Gaussian tail of a level maximum

`P(max_{k < 2ⁿ} ‖g_{n,k}‖ > t) ≤ 4 · 2ⁿ e^{-t²/8}`: a union bound over the `2ⁿ` planar Gaussian
vectors and their two coordinates, using `bridge_gaussian_tail` and `‖x‖ ≤ 2 max_i |x_i|`.
-/

namespace KPZ.Foundations.BridgeTail

open KPZ Foundations.Bridge MeasureTheory
open scoped ENNReal

noncomputable section

/-- Gaussian tail of the maximum of the `2ⁿ` coefficients of level `n`. -/
public theorem measure_lvlMax_gt_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    coefficientMeasure {g | t < lvlMax g n} ≤
      ENNReal.ofReal (4 * 2 ^ n * Real.exp (-(t ^ 2 / 8))) := by
  set a : ℝ := t / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  let bad (p : Fin (2 ^ n) × Fin 2) : Set (ℕ → Plane) :=
    {g | a < |g (levelIndex ⟨n, p.1⟩) p.2|}
  have hsub : {g | t < lvlMax g n} ⊆ ⋃ p, bad p := by
    intro g hg
    by_contra hn
    have hbound (k : Fin (2 ^ n)) : ‖g (levelIndex ⟨n, k⟩)‖ ≤ 2 * a :=
      KPZ.norm_le_two_mul ha0 fun i => le_of_not_gt fun h =>
        hn (Set.mem_iUnion.2 ⟨(k, i), h⟩)
    have hm : lvlMax g n ≤ 2 * a :=
      lvlMax_le hbound
    exact (not_lt_of_ge (by rwa [ha, mul_div_cancel₀ _ two_ne_zero] at hm)) hg
  have hexp : Real.exp (-(a ^ 2 / 2)) = Real.exp (-(t ^ 2 / 8)) := by
    rw [ha]; congr 1; ring
  calc coefficientMeasure _ ≤ coefficientMeasure (⋃ p, bad p) := measure_mono hsub
    _ ≤ ∑ p, coefficientMeasure (bad p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin (2 ^ n) × Fin 2, ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) :=
      Finset.sum_le_sum fun p _ => bridge_gaussian_tail (coefficient_hasLaw _ _) ha0
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * 2 * (2 * Real.exp (-(t ^ 2 / 8)))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, ← hexp, ENNReal.ofReal_mul (by positivity)]
      simp
    _ = _ := by congr 1; ring

end

end KPZ.Foundations.BridgeTail
