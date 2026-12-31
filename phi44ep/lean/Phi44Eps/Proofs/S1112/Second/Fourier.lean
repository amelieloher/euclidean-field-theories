module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proposition 12.4, the bound of the Fourier transform

Paper `paper/phi44eps.tex`, line 4443 (e.ampl.Dhat) and the end of Step 3 of the proof (lines 4501–4506): the solution e.ampl.Dsolved of the equation of `𝒟̂_r(q)`, the bound `(r/s)^{2α+Cε}` of the exponential
and `|θ̂_s(q)| ≤ C ε² s^{α+2} |q|²`. The integral over `s` converges, because `2α + Cε < α + 2`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.SecondOrder

/-- The powers of the lengths in the integral over `s`. -/
private theorem rpow_split {r s β p : ℝ} (hr : 0 < r) (hs : 0 < s) : (r / s) ^ β * s ^ p / s = r ^ β * s ^ (p - β - 1) := by
  rw [Real.div_rpow hr.le hs.le, Real.rpow_sub hs, Real.rpow_sub hs, Real.rpow_one]
  ring

/-- **Proposition 12.4**, first part (`p.ampl.bounds`, e.ampl.Dhat, line 4443), from the bound of the forcing and the formula of the solution. -/
theorem secondOrderBoundsFourier_of (h1 : Phi44Eps.CovarianceForcingBound.Stmt) (h2 : Phi44Eps.CovarianceDefectFormula.Stmt) : Phi44Eps.SecondOrderBounds.partFourier.Stmt := by
  obtain ⟨C₁, ε₁, hε₁, H1⟩ := h1
  obtain ⟨C₂, ε₂, hε₂, H2⟩ := h2
  refine ⟨2 * |C₁|, min (min ε₁ ε₂) (min (1 / 5) (1 / (10 * (|C₂| + 1)))), by positivity, fun ε h0 hlt r hr q => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 5 ∧ ε < 1 / (10 * (|C₂| + 1)) := by simpa only [lt_min_iff] using hlt
  obtain ⟨hE, -, hD⟩ := H2 ε h0 e2 r hr q
  have hsmall : C₂ * ε ≤ 1 / 10 := by
    rw [lt_div_iff₀ (by positivity)] at e4
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le]
  set α : ℝ := alphaExp ε with hα
  set β : ℝ := 2 * α + C₂ * ε with hβ
  have hγ : 1 / 4 ≤ α + 2 - β := by
    have : α = (3 + ε) / 2 := rfl
    linarith
  set m : ℝ := |C₁| * ε ^ 2 * ‖q‖ ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hint : IntegrableOn (fun s : ℝ => m * r ^ β * s ^ (α + 2 - β - 1)) (Ioc 0 r) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hval : ∫ s in Ioc 0 r, m * r ^ β * s ^ (α + 2 - β - 1) = m * r ^ (α + 2) / (α + 2 - β) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith), sub_zero, mul_div_assoc', mul_assoc m,
      ← Real.rpow_add hr, add_sub_cancel]
  rw [hD, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg]
  have hI := norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)) (f := fun s =>
    Real.exp (∫ t in s..r, cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q) / t) * signedFourier (covForcing ε s) q / s)
  · rw [hval, Real.norm_eq_abs] at hI
    have h4 : m * r ^ (α + 2) / (α + 2 - β) ≤ 4 * (m * r ^ (α + 2)) := by
      have hx : 0 ≤ m * r ^ (α + 2) := mul_nonneg hm0 (Real.rpow_nonneg hr.le _)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hγ hx]
    calc _ ≤ 1 / 2 * (4 * (m * r ^ (α + 2))) := mul_le_mul_of_nonneg_left (hI.trans h4) (by norm_num)
      _ = _ := by rw [hm]; ring
  · have hs0 : 0 < s := hs.1
    have hF := ((H1 ε h0 e1).2 s hs0).2.2.2 q
    have hF' : |signedFourier (covForcing ε s) q| ≤ m * s ^ (α + 2) := by
      refine hF.trans ?_
      calc C₁ * ε ^ 2 * s ^ (alphaExp ε + 2) * ‖q‖ ^ 2 ≤ |C₁| * ε ^ 2 * s ^ (alphaExp ε + 2) * ‖q‖ ^ 2 := by gcongr; exact le_abs_self _
        _ = _ := by rw [hm]; ring
    rw [norm_div, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, Real.norm_of_nonneg hs0.le]
    calc _ ≤ (r / s) ^ β * (m * s ^ (α + 2)) / s := by
          refine div_le_div_of_nonneg_right (mul_le_mul (hE s hs).2 hF' (abs_nonneg _) (by positivity)) hs0.le
      _ = m * ((r / s) ^ β * s ^ (α + 2) / s) := by ring
      _ = _ := by rw [rpow_split hr hs0]; ring

end Phi44Eps.Proofs.SecondOrder
