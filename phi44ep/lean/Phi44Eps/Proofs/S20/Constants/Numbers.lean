module

public import Phi44Eps.Proofs.S20.Constants.Density
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S20.Constants.Weights
import Phi44Eps.Proofs.S20.Diagram.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The value of the density (Lemma 20.12, e.lower.density)

Paper `paper/phi44eps.tex`, lines 9142–9146: `6 α g_*² Ξ^{2ε} I(1) = γ₂ ε² + O(ε^{5/2})`, since `g_* = 2π²ε/9 + O(ε²)`, `I(1) = 9γ₂/(4π⁴) + O(ε)` and `1 ≤ Ξ^{2ε} ≤ ε^{-2ε} = 1 + O(ε^{1/2})`. As `Ξ ≤ 1/ε`, the error is at most
`C Ξ^{-1/2} ε²`.
-/

public section

namespace Phi44Eps.Proofs.LowerConst

private theorem near_mul {x y x₀ y₀ K₁ K₂ s : ℝ} (hs1 : s ≤ 1) (hK₁ : 0 ≤ K₁) (h₁ : |x - x₀| ≤ K₁ * s) (h₂ : |y - y₀| ≤ K₂ * s) :
    |x * y - x₀ * y₀| ≤ ((|x₀| + K₁) * K₂ + |y₀| * K₁) * s := by
  have h3 : |x| ≤ |x₀| + K₁ := by
    have h4 : |x| ≤ |x₀| + |x - x₀| := by
      have := abs_add_le x₀ (x - x₀)
      rwa [add_sub_cancel] at this
    have : K₁ * s ≤ K₁ := mul_le_of_le_one_right hK₁ hs1
    linarith
  calc |x * y - x₀ * y₀| = |x * (y - y₀) + y₀ * (x - x₀)| := by congr 1; ring
    _ ≤ |x| * |y - y₀| + |y₀| * |x - x₀| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ (|x₀| + K₁) * (K₂ * s) + |y₀| * (K₁ * s) := by gcongr
    _ = _ := by ring

/-- `1 ≤ Ξ^{2ε} ≤ 1 + C ε^{1/2}`. -/
private theorem xi_rpow_le {ε Ξ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hΞ : 1 ≤ Ξ) (hΞε : Ξ ≤ ε⁻¹) : |Ξ ^ (2 * ε) - 1| ≤ 4 * Real.exp 4 * ε ^ (1 / 2 : ℝ) := by
  have h1 : 1 ≤ Ξ ^ (2 * ε) := Real.one_le_rpow hΞ (by positivity)
  have hs : ε ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have hlog : Real.log ε⁻¹ * ε ≤ 2 * ε ^ (1 / 2 : ℝ) := by
    have h2 := Real.log_le_rpow_div (inv_pos.2 hε).le (show (0 : ℝ) < 1 / 2 by norm_num)
    have h3 : ε⁻¹ ^ (1 / 2 : ℝ) * ε = ε ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      nth_rewrite 2 [← Real.rpow_one ε]
      rw [← Real.rpow_add hε]; norm_num
    calc Real.log ε⁻¹ * ε ≤ ε⁻¹ ^ (1 / 2 : ℝ) / (1 / 2) * ε := mul_le_mul_of_nonneg_right h2 hε.le
      _ = 2 * (ε⁻¹ ^ (1 / 2 : ℝ) * ε) := by ring
      _ = _ := by rw [h3]
  have h4 : Ξ ^ (2 * ε) ≤ Real.exp (4 * ε ^ (1 / 2 : ℝ)) := by
    calc Ξ ^ (2 * ε) ≤ ε⁻¹ ^ (2 * ε) := Real.rpow_le_rpow (by linarith) hΞε (by positivity)
      _ = Real.exp (Real.log ε⁻¹ * (2 * ε)) := Real.rpow_def_of_pos (inv_pos.2 hε) _
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hp : 0 ≤ 4 * ε ^ (1 / 2 : ℝ) := by positivity
  have h5 : Real.exp (4 * ε ^ (1 / 2 : ℝ)) - 1 ≤ 4 * ε ^ (1 / 2 : ℝ) * Real.exp 4 := by
    have h6 := Real.one_sub_le_exp_neg (4 * ε ^ (1 / 2 : ℝ))
    have h7 : Real.exp (4 * ε ^ (1 / 2 : ℝ)) * Real.exp (-(4 * ε ^ (1 / 2 : ℝ))) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h8 := Real.exp_pos (4 * ε ^ (1 / 2 : ℝ))
    have h9 : Real.exp (4 * ε ^ (1 / 2 : ℝ)) ≤ Real.exp 4 := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ 4 * ε ^ (1 / 2 : ℝ) * Real.exp (4 * ε ^ (1 / 2 : ℝ)) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 hp
  rw [abs_of_nonneg (by linarith)]
  linarith

private theorem exists_near_mul (x₀ y₀ : ℝ) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y s : ℝ, s ≤ 1 → |x - x₀| ≤ K₁ * s → |y - y₀| ≤ K₂ * s →
    |x * y - x₀ * y₀| ≤ K * s := ⟨(|x₀| + K₁) * K₂ + |y₀| * K₁, by positivity, fun _ _ _ hs1 h₁ h₂ => near_mul hs1 hK₁ h₁ h₂⟩

/-- The product of the four numbers. -/
private theorem exists_product (a G : ℝ) {k₁ k₂ k₃ : ℝ} (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃) : ∃ K : ℝ, 0 ≤ K ∧ ∀ α y X D s : ℝ, 0 ≤ s → s ≤ 1 → |α - 3 / 2| ≤ 1 * s →
    |y - a| ≤ k₁ * s → |X - 1| ≤ k₂ * s → |D - G| ≤ k₃ * s → α * (y * y) * X ≤ K ∧ |α * (y * y) * X * D - 3 / 2 * (a * a) * 1 * G| ≤ K * s := by
  have haa : 0 ≤ a * a := mul_self_nonneg a
  obtain ⟨c₁, q₁, m₁⟩ := exists_near_mul a a h₁ h₁
  obtain ⟨c₂, q₂, m₂⟩ := exists_near_mul (3 / 2) (a * a) zero_le_one q₁
  obtain ⟨c₃, q₃, m₃⟩ := exists_near_mul (3 / 2 * (a * a)) 1 q₂ h₂
  obtain ⟨c₄, q₄, m₄⟩ := exists_near_mul (3 / 2 * (a * a) * 1) G q₃ h₃
  refine ⟨3 / 2 * (a * a) * 1 + c₃ + c₄, by positivity, fun α y X D s hs hs1 e₁ e₂ e₃ e₄ => ?_⟩
  have r₃ := m₃ _ _ s hs1 (m₂ _ _ s hs1 e₁ (m₁ _ _ s hs1 e₂ e₂)) e₃
  have r₄ := m₄ _ _ s hs1 r₃ e₄
  have h0 : 0 ≤ 3 / 2 * (a * a) * 1 := by positivity
  constructor
  · have := (abs_le.1 r₃).2
    have : c₃ * s ≤ c₃ := mul_le_of_le_one_right q₃ hs1
    linarith
  · exact r₄.trans (mul_le_mul_of_nonneg_right (by linarith) hs)

theorem exists_density_value (h : Phi44Eps.FixedPointData.Stmt) : ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε < ε₀ → B.ε ≤ 1 / 5 → 1 ≤ B.Ξ → B.Ξ ≤ B.ε⁻¹ →
    0 < B.gStar ∧ coef B ≤ K * B.ε ^ 2 ∧ 0 ≤ density B ∧ |density B - gammaTwo * B.ε ^ 2| ≤ K * B.Ξ ^ (-(1 / 2) : ℝ) * B.ε ^ 2 := by
  obtain ⟨ε₀, C, hε₀, hdata⟩ := h
  obtain ⟨C', hC', hI⟩ := Phi44Eps.Proofs.diagramIntegral
  have hπ := Real.pi_pos
  obtain ⟨K, hK, hprod⟩ := exists_product (2 * Real.pi ^ 2 / 9) (9 * gammaTwo / (4 * Real.pi ^ 4)) (abs_nonneg C) (show 0 ≤ 4 * Real.exp 4 by positivity) hC'.le
  have hval : 6 * (3 / 2 * (2 * Real.pi ^ 2 / 9 * (2 * Real.pi ^ 2 / 9)) * 1 * (9 * gammaTwo / (4 * Real.pi ^ 4))) = gammaTwo := by
    field_simp; ring
  generalize 2 * Real.pi ^ 2 / 9 = a at *
  refine ⟨6 * K + 1, ε₀, by positivity, hε₀, fun B hε hεε hε1 hΞ hΞε => ?_⟩
  obtain ⟨-, hg, hg0, -⟩ := hdata B.ε hε hεε
  obtain ⟨-, hD, -⟩ := hI B.ε hε hε1
  have hΞ0 : 0 < B.Ξ := by linarith
  set s := B.Ξ ^ (-(1 / 2) : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΞ (by norm_num)
  have hεs' : B.ε ^ (1 / 2 : ℝ) ≤ s := by
    have h1 : B.ε ≤ B.Ξ⁻¹ := by rwa [le_inv_comm₀ hε hΞ0]
    calc B.ε ^ (1 / 2 : ℝ) ≤ B.Ξ⁻¹ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hε.le h1 (by norm_num)
      _ = s := by rw [Real.inv_rpow hΞ0.le, ← Real.rpow_neg hΞ0.le]
  have hεs : B.ε ≤ s := by
    refine le_trans ?_ hεs'
    have := Real.rpow_le_rpow_of_exponent_ge hε (by linarith) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hgε : fixedCoupling B.ε = B.ε * (fixedCoupling B.ε / B.ε) := by field_simp
  set y := fixedCoupling B.ε / B.ε with hy
  have n1 : |y - a| ≤ |C| * s := by
    have h1 : B.ε * |y - a| ≤ B.ε * (|C| * B.ε) := by
      calc B.ε * |y - a| = |fixedCoupling B.ε - a * B.ε| := by
            rw [hgε, show B.ε * y - a * B.ε = B.ε * (y - a) by ring, abs_mul, abs_of_pos hε]
        _ ≤ C * B.ε ^ 2 := hg
        _ ≤ |C| * B.ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
        _ = _ := by ring
    exact (le_of_mul_le_mul_left h1 hε).trans (mul_le_mul_of_nonneg_left hεs (abs_nonneg C))
  have n0 : |B.α - 3 / 2| ≤ 1 * s := by
    rw [show B.α - 3 / 2 = B.ε / 2 by unfold LowerBlock.α alphaExp; ring, abs_of_pos (by positivity)]
    linarith
  obtain ⟨n4, n5⟩ := hprod B.α y (B.Ξ ^ (2 * B.ε)) (Phi44Eps.diagramIntegral (alphaExp B.ε) 1) s hs0.le hs1 n0 n1
    ((xi_rpow_le hε (by linarith) hΞ hΞε).trans (mul_le_mul_of_nonneg_left hεs' (by positivity))) (hD.trans (mul_le_mul_of_nonneg_left hεs hC'.le))
  have hcoef : coef B = 6 * B.ε ^ 2 * (B.α * (y * y) * B.Ξ ^ (2 * B.ε)) := by
    rw [coef, LowerBlock.gStar, hgε]; ring
  have hε2 : 0 < B.ε ^ 2 := by positivity
  refine ⟨hg0, ?_, ?_, ?_⟩
  · rw [hcoef]
    calc _ ≤ 6 * B.ε ^ 2 * K := mul_le_mul_of_nonneg_left n4 (by positivity)
      _ ≤ _ := by linarith
  · have hα : 0 ≤ B.α := by unfold LowerBlock.α alphaExp; linarith
    have hI0 : 0 ≤ Phi44Eps.diagramIntegral B.α 1 :=
      div_nonneg (MeasureTheory.integral_nonneg fun p => diagramIntegrand_nonneg _ _ p) (by positivity)
    unfold density coef
    positivity
  · have h1 : density B - gammaTwo * B.ε ^ 2 = 6 * B.ε ^ 2 * (B.α * (y * y) * B.Ξ ^ (2 * B.ε) * Phi44Eps.diagramIntegral (alphaExp B.ε) 1 -
        3 / 2 * (a * a) * 1 * (9 * gammaTwo / (4 * Real.pi ^ 4))) := by
      rw [density, hcoef]
      change 6 * B.ε ^ 2 * (B.α * (y * y) * B.Ξ ^ (2 * B.ε)) * Phi44Eps.diagramIntegral (alphaExp B.ε) 1 - _ = _
      linear_combination B.ε ^ 2 * hval
    rw [h1, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 6 * B.ε ^ 2 * (K * s) := mul_le_mul_of_nonneg_left n5 (by positivity)
      _ = 6 * K * s * B.ε ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

end Phi44Eps.Proofs.LowerConst
