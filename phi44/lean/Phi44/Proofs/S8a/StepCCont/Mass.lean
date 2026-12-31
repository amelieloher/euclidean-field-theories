module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepCCont.Constant
import Phi44.Proofs.S8a.StepCCont.Move
import Phi44.Proofs.S8a.StepCCont.Symmetry
import Phi44.Proofs.S8a.StepC.MassProjection
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.Linarith

/-! # The scalar mass estimate after the one-step expansion -/

open Matrix Real

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {θ ν ν' r r' g g' t : ℝ} {H : TorusField (b * N) → ℝ}
variable {E : TorusField N → ℝ}

omit [NeZero b] in
private theorem stepCCont_mass_total_lower (hb : 3 ≤ b) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (1 / 9 : ℝ) ≤ ((1 + u * tau b (m + 1))⁻¹)^2 := by
  obtain ⟨hl, hh⟩ := tau_mem_Icc hb (m + 1)
  have hp : 0 < 1 + u * tau b (m + 1) := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.1.le hl)
  have h3 : 1 + u * tau b (m + 1) ≤ 3 := by
    have := mul_le_mul hu.2 hh hl (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [this]
  have hi : (1 / 3 : ℝ) ≤ (1 + u * tau b (m + 1))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hp h3
  nlinarith only [sq_nonneg ((1 + u * tau b (m + 1))⁻¹ - 1 / 3), hi]

/-- Step 5, with the three bounds on the totals before substituting
their small-coupling estimates. The original and fitted stiffness may differ. -/
public theorem stepCCont_mass_step {Cs Ce Cm t' : ℝ}
    (hb : 3 ≤ b) (ho : Odd b)
    (hc : IsCoords b m (b * N) θ t H ν r g)
    (hC : (refCov b m (b * N) ν t).PosDef)
    (hcf : 0 ≤ matrixTotal (refCov b m (b * N) ν t)⁻¹)
    (hTf : matrixTotal (refInvDerivT b m (b * N) ν t) ≠ 0) :
    let H' := rgStep b N H
    let J := refJ b m N ν t
    let S := stepS b m N ν t
    t' ∈ Set.Ioc 0 1 →
    IsCoords b (m + 1) N θ t' H' ν' r' g' →
    matrixTotal (refCov b (m + 1) N ν' t')⁻¹ = matrixTotal (refCov b (m + 1) N ν t')⁻¹ →
    matrixTotal (refInvDerivT b (m + 1) N ν' t') = matrixTotal (refInvDerivT b (m + 1) N ν t') →
    matrixTotal (refInvDerivT b (m + 1) N ν' t') = ((1 + t' * tau b (m + 1))⁻¹)^2 →
    coordB b (m + 1) N t' H' ν = (((b : ℝ)^2 * ν * r) • refInvDerivT b (m + 1) N ν t') +
      Jᵀ * coordF2 b m (b * N) t H ν r * J - (6 * (ν^4 * g^2)) • S +
        refAvgHessian b (m + 1) N ν t' E →
    |matrixTotal S| ≤ Cs →
    |matrixTotal (refAvgHessian b (m + 1) N ν t' E)| ≤ Ce →
    |matrixTotal (refAvgHessian b (m + 1) N ν' t' H' -
      refAvgHessian b (m + 1) N ν t' H')| ≤ Cm →
    |r' - (b : ℝ)^2 * r| ≤ 18 * (96 * Cs * g^2 + Ce + Cm) +
      2 * (b : ℝ)^2 * (|ν' - ν| * |r|) := by
  intro H' J S ht' hc' hCm hTm hT hB hS hE hmove
  let F := coordF2 b m (b * N) t H ν r
  have hsym : MatrixTranslationInvariant F := stepCCont_coordF2_translation hc hC
  have hF : matrixTotal F = 0 := (stepCCont_coordF2_moments hc hTf).1
  obtain ⟨c, hJ⟩ := stepCCont_refJ_constant (m := m) (N := N) ho hC hcf
  have hzero := stepC_contract_zero_total F J hsym hF c hJ
  have hmass := stepCCont_fitted_mass_identity hc' hCm hTm hB hzero
  have hcoef : 6 * (ν^4 * g^2) ≤ 96 * g^2 := by
    have hνabs : |ν| ≤ 2 := abs_le.mpr ⟨by linarith only [hc.2.1.1], hc.2.1.2⟩
    have hs := pow_le_pow_left₀ (abs_nonneg ν) hνabs 4
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ ν^4)] at hs
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg g)]
  have he : |(ν' * r' - (b : ℝ)^2 * ν * r) * matrixTotal (refInvDerivT b (m + 1) N ν' t')| ≤
      96 * Cs * g^2 + Ce + Cm := by
    rw [hmass]
    refine (abs_add_le ..).trans (add_le_add ?_ hmove)
    refine (abs_add_le ..).trans (add_le_add ?_ hE)
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 6 * (ν^4 * g^2))]
    calc
      _ ≤ (96 * g^2) * Cs := mul_le_mul hcoef hS (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hl : 1 / 9 ≤ matrixTotal (refInvDerivT b (m + 1) N ν' t') :=
    hT ▸ stepCCont_mass_total_lower (m := m) hb ht'
  exact stepCCont_mass_error hc'.2.1.1 hl (sq_nonneg (b : ℝ)) he

end Phi44.Proofs
