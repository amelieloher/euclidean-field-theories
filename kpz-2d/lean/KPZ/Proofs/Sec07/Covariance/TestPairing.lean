module

import KPZ.Proofs.Common.CellTests
public import KPZ.Proofs.Sec07.Covariance.CellFourier
import KPZ.Proofs.Foundations.Maps.Torus

/-! Pairing the periodized directional test with a continuous field using Parseval. -/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace KPZ.Covariance

private theorem test_cellCoeff (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (m : Fin 2 → ℤ) :
    cellCoeff l (fun x => (directionalTestNumerator η ψ d 0 x : ℂ)) m =
      ((l.toReal ^ 2)⁻¹ : ℝ) * angularTransform (directionalTestNumerator η ψ d 0) (angularFrequency l m) := by
  rw [cellCoeff, angularTransform_eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have hh := KPZ.cell_contains_test hl hlt (test_support η ψ hd hd₁)
  rw [notMem_support.mp (fun hm => hx (hh hm)), Complex.ofReal_zero, zero_mul]

public theorem test_pairing_hasSum (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {g : Plane → ℝ} (hg : Continuous g) :
    HasSum (fun m => star (angularTransform (directionalTestNumerator η ψ d 0)
      (angularFrequency l m)) * cellCoeff l (fun x => (g x : ℂ)) m)
      ((∫ x in cell l, periodize l (directionalTestNumerator η ψ d 0) x * g x : ℝ) : ℂ) := by
  let f := directionalTestNumerator η ψ d 0
  have h := (cell_parseval (zero_lt_one.trans_le hl) hlt
    (Complex.continuous_ofReal.comp (test_regular η ψ hd).1.continuous)
    (Complex.continuous_ofReal.comp hg)).mul_left ((l.toReal ^ 2 : ℝ) : ℂ)
  have hr : l.toReal ^ 2 * (l.toReal ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne')
  have hc (z : ℂ) : ((l.toReal ^ 2 : ℝ) : ℂ) * z * ↑((l.toReal ^ 2)⁻¹) = z := by
    rw [mul_right_comm, ← Complex.ofReal_mul, hr, Complex.ofReal_one, one_mul]
  change HasSum (fun m => ((l.toReal ^ 2 : ℝ) : ℂ) *
    (star (cellCoeff l (fun x => (f x : ℂ)) m) * cellCoeff l (fun x => (g x : ℂ)) m))
    (((l.toReal ^ 2 : ℝ) : ℂ) * (((l.toReal ^ 2)⁻¹ : ℝ) *
      ∫ x in cell l, star (f x : ℂ) * (g x : ℂ))) at h
  have ht := test_cellCoeff η ψ hd hd₁ hl hlt
  change ∀ m, cellCoeff l (fun x => (f x : ℂ)) m =
    ((l.toReal ^ 2)⁻¹ : ℝ) * angularTransform f (angularFrequency l m) at ht
  simp only [ht, star_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, hc, hr, one_mul,
    ← Complex.ofReal_mul, integral_complex_ofReal] at h
  have he : (∫ x in cell l, f x * g x) = ∫ x in cell l, periodize l f x * g x := by
    apply setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l)
    intro x hx
    change f x * g x = periodize l f x * g x
    exact congrArg (· * g x) (KPZ.periodize_eq_on_cell hl hlt (test_support η ψ hd hd₁) hx).symm
  rw [← he]
  exact h

public theorem test_mode_bounded (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖star (angularTransform (directionalTestNumerator η ψ d 0) k)‖ ≤ B := by
  let f := directionalTestNumerator η ψ d 0
  refine ⟨∫ x, ‖f x‖, integral_nonneg (fun _ => norm_nonneg _), fun k => ?_⟩
  rw [norm_star, angularTransform_eq]
  obtain ⟨hf, hc⟩ := test_regular η ψ hd
  refine norm_integral_le_of_norm_le (hf.continuous.integrable_of_hasCompactSupport hc).norm ?_
  exact Filter.Eventually.of_forall fun x => by
    simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, f, le_rfl]

end KPZ.Covariance
