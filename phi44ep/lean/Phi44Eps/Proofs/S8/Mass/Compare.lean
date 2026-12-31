module

public import Phi44Eps.Proofs.S8.Mass.Response
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S8.Bonds.Bounds
import Phi44Eps.Proofs.S8.Mass.Kernels

/-!
# The response at the length `R_*`

Paper `paper/phi44eps.tex`, lines 2387, 2408 and 2412. The first bound of e.crit.kernels gives `θ_{R_*,R} χ_R ≤ C (𝒯(0) + χ_R + ∑ J_R 𝒯)` (`exists_response_le`); for `R < 2R_*` it holds because `θ_{R_*,R} ≤ C`. The term
`i = 0` gives `𝒯(0) ≤ C θ_{R_*,R} χ_R` (`exists_diagonal_le`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionMass

private theorem alpha_bounds {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : 1 ≤ alphaExp ε ∧ alphaExp ε ≤ 2 := by
  unfold alphaExp
  constructor <;> linarith only [hε.1, hε.2]

theorem exists_response_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (C₁ : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → R₀ ≤ R → cutSusceptibility ε g lam R < ⊤ →
    0 < cutChi ε g lam R → response ε g lam R R₀ ≤ C₁ * (R / R₀) ^ (7 / 4 : ℝ) →
      response ε g lam R R₀ * cutChi ε g lam R ≤ B * (pairSum ε g lam R 0 + (cutChi ε g lam R + ∑' i, bondKernel ε R i * pairSum ε g lam R i)) := by
  obtain ⟨c, hc, D, hd⟩ := exists_cutMass_bounds hR₀
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  obtain ⟨C, hC⟩ := bondKernelBounds R₀ hR0
  have hD : 0 < D := hc.trans_le ((hd 0 ⟨le_rfl, by norm_num⟩).1.trans (hd 0 ⟨le_rfl, by norm_num⟩).2)
  refine ⟨2 * D * (|C| + 1) + 4 * |C₁|, by positivity, fun ε g lam R hp hR hχ hX hθ => ?_⟩
  have hR1 := hR0.trans_le hR
  have hε := range hp
  have hT := pairSum_nonneg hp hR1 hχ
  have hJ0 := bondKernel_nonneg hε hR1
  have hJ := isInteractionKernel_bondKernel hε hR1
  obtain ⟨hJT, -⟩ := insertedChi_eq_sum hp hR1 hχ hJ0 hJ.1 hJ.2.2
  have hj : 0 ≤ ∑' i, bondKernel ε R i * pairSum ε g lam R i := tsum_nonneg fun i => mul_nonneg (hJ0 i) (hT i)
  have hT0 := hT 0
  rcases le_or_gt (2 * R₀) R with h | h
  · -- the kernels are comparable
    have hs := hasSum_response hp hR0 hR1 hχ hX
    have h1 := ((hJT.hasSum.mul_left |C|).add (hasSum_ite_eq (0 : Site) (pairSum ε g lam R 0))).mul_left (2 * D)
    have h2 : ∀ i, flowKernel ε R₀ i * pairSum ε g lam R i ≤ 2 * D * (|C| * (bondKernel ε R i * pairSum ε g lam R i) + if i = 0 then pairSum ε g lam R 0 else 0) := fun i => by
      have hk0 : 0 ≤ smoothingKernel R₀ i := Kernels.heatKernel_nonneg (sq_nonneg R₀) i
      have hα := alpha_bounds hε
      have h3 : alphaExp ε * cutMass ε R₀ ≤ 2 * D := mul_le_mul hα.2 (hd ε hε).2 (cutMass_nonneg hε hR0) two_pos.le
      have h4 : smoothingKernel R₀ i * pairSum ε g lam R i ≤ |C| * (bondKernel ε R i * pairSum ε g lam R i) + if i = 0 then pairSum ε g lam R 0 else 0 := by
        by_cases hi : i = 0
        · rw [ite_eq_left hi, hi, bondKernel_zero, zero_mul, mul_zero, zero_add]
          exact mul_le_of_le_one_left hT0 (Kernels.heatKernel_le_one (sq_nonneg R₀) 0)
        · rw [ite_eq_right hi, add_zero, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (((hC ε hε R i hi).1 h).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hJ0 i))) (hT i)
      rw [flowKernel, mul_assoc]
      exact mul_le_mul h3 h4 (mul_nonneg hk0 (hT i)) (by positivity)
    refine (hasSum_le h2 hs h1).trans ?_
    have a1 := mul_nonneg hD.le (mul_nonneg (abs_nonneg C) (add_nonneg hT0 hX.le))
    have a2 := mul_nonneg hD.le (add_nonneg hX.le hj)
    have a3 := mul_nonneg (abs_nonneg C₁) (add_nonneg hT0 (add_nonneg hX.le hj))
    linarith only [a1, a2, a3]
  · -- the response is bounded
    have h1 : (R / R₀) ^ (7 / 4 : ℝ) ≤ 4 := by
      have h2 : R / R₀ ≤ 2 := (div_le_iff₀ hR0).2 h.le
      refine (Real.rpow_le_rpow (by positivity) h2 (by norm_num)).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (7 / 4 : ℝ) ≤ 2)).trans ?_)
      norm_num
    have h3 : response ε g lam R R₀ ≤ 4 * |C₁| := by
      refine hθ.trans ((mul_le_mul (le_abs_self C₁) h1 (by positivity) (abs_nonneg C₁)).trans_eq (mul_comm _ _))
    have a0 := mul_le_mul_of_nonneg_right h3 hX.le
    have a1 := mul_nonneg (mul_nonneg hD.le (add_nonneg (abs_nonneg C) zero_le_one)) (add_nonneg hT0 (add_nonneg hX.le hj))
    have a2 := mul_nonneg (abs_nonneg C₁) (add_nonneg hT0 hj)
    linarith only [a0, a1, a2]

theorem exists_diagonal_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) : ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → R₀ ≤ R → cutSusceptibility ε g lam R < ⊤ →
    0 < cutChi ε g lam R → pairSum ε g lam R 0 ≤ C * (response ε g lam R R₀ * cutChi ε g lam R) := by
  obtain ⟨c, hc, D, hd⟩ := exists_cutMass_bounds hR₀
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  have hk : 0 < smoothingKernel R₀ 0 := Kernels.heatKernel_pos (by positivity) 0
  refine ⟨(c * smoothingKernel R₀ 0)⁻¹, by positivity, fun ε g lam R hp hR hχ hX => ?_⟩
  have hR1 := hR0.trans_le hR
  have hε := range hp
  have hT := pairSum_nonneg hp hR1 hχ
  have hs := hasSum_response hp hR0 hR1 hχ hX
  have hα := alpha_bounds hε
  have hQ (i : Site) : 0 ≤ flowKernel ε R₀ i :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hα.1) (cutMass_nonneg hε hR0)) (Kernels.heatKernel_nonneg (sq_nonneg R₀) i)
  have h1 := le_hasSum hs 0 fun i _ => mul_nonneg (hQ i) (hT i)
  have h2 : c * smoothingKernel R₀ 0 ≤ flowKernel ε R₀ 0 := by
    refine mul_le_mul_of_nonneg_right ?_ hk.le
    exact (hd ε hε).1.trans (le_mul_of_one_le_left (cutMass_nonneg hε hR0) hα.1)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right h2 (hT 0)).trans h1

end Phi44Eps.Proofs.InsertionMass
