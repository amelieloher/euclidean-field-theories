module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.Expand.Average
import Phi44.Proofs.S8a.Expand.Jets
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The averaged derivatives dictated by Definition 8.1 and line 1838. -/

open Finset MeasureTheory Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs.Expand

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}

/-- The reference measure is a probability measure by its Gaussian definition. -/
public theorem refLaw_probability : IsProbabilityMeasure (refLaw b m N ν t) := by
  unfold refLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem centered_quartic_avg (hS : (refCov b m N ν t).PosDef) (xs : Fin 2 → TorusSite N) :
    Integrable (fun φ => derivEntry 2 (quarticPart b m N ν t g) φ xs) (refLaw b m N ν t) ∧
      (∫ φ, derivEntry 2 (quarticPart b m N ν t g) φ xs ∂refLaw b m N ν t) = 0 := by
  let μ := refLaw b m N ν t
  let _ : IsProbabilityMeasure μ := refLaw_probability
  let J := condMean b 0 m N ν t
  let S := refCov b m N ν t
  let q (x : TorusSite (b ^ (m - 0) * N)) (φ : TorusField N) :=
    (J *ᵥ φ) x ^ 2 - levelZeroCov b m N ν t x x
  have hh (x : TorusSite (b ^ (m - 0) * N)) :
      Integrable (q x) μ ∧ (∫ φ, q x φ ∂μ) = 0 := by
    obtain ⟨hi, ha⟩ := refLaw_linear_square (d := J x) hS.posSemidef
    change Integrable (fun φ => (J *ᵥ φ) x ^ 2) μ at hi
    have hc : levelZeroCov b m N ν t x x = ∑ y, ∑ z, J x y * S y z * J x z := by
      change (J * S * Jᵀ) x x = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
      exact sum_comm
    refine ⟨hi.sub (integrable_const _), ?_⟩
    change (∫ φ, (J *ᵥ φ) x ^ 2 - levelZeroCov b m N ν t x x ∂μ) = _
    rw [integral_sub hi (integrable_const _)]
    change (∫ φ, (∑ y, J x y * φ y) ^ 2 ∂μ) - _ = _
    rw [ha, integral_const, probReal_univ, one_smul, hc, sub_self]
  simp only [quartic_entry_two]
  change Integrable (fun φ => (3 * ν ^ 2 * g) * ∑ x, (J x (xs 0) * J x (xs 1)) * q x φ) μ ∧ _
  have hi (x : TorusSite (b ^ (m - 0) * N)) :
      Integrable (fun φ => (J x (xs 0) * J x (xs 1)) * q x φ) μ := (hh x).1.const_mul _
  refine ⟨(integrable_finsetSum _ fun x _ => hi x).const_mul _, ?_⟩
  change (∫ φ, (3 * ν ^ 2 * g) * ∑ x, (J x (xs 0) * J x (xs 1)) * q x φ ∂μ) = _
  simp only [integral_const_mul, integral_finsetSum _ (fun x _ => hi x), fun x => (hh x).2,
    mul_zero, sum_const_zero]

private theorem matrix_decay_env (r : ℝ) (x y : TorusSite N) :
    Real.exp (-r * torusDist x y) ≤ env r 1 ![x, y] := by
  unfold env
  simp only [Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hself : torusDist x x = 0 := by simp [torusDist, cdist]
  simpa only [hself, zero_add] using
    (single_le_sum (f := fun z => Real.exp (-r * (torusDist z x + torusDist z y)))
      (fun _ _ => Real.exp_nonneg _) (mem_univ x))

/-- The order-two, four and six averages satisfy the bounds used to recover the derivatives at zero. -/
public theorem coordinate_averages {r ρ θ ε D : ℝ} {H : TorusField N → ℝ}
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hc : IsCoords b m N θ t H ν r g)
    (hS : (refCov b m N ν t).PosDef)
    (hd : ∀ x y, |refInvDerivT b m N ν t x y| ≤ D * Real.exp (-ρ * torusDist x y))
    (hrem : RemainderLE b m N ρ θ t H ν r g ε) (hr : |r| ≤ ε) :
    ∀ k, 1 ≤ k → k < 8 → Even k → ∀ xs : Fin k → TorusSite N,
      Integrable (fun φ => derivEntry k (expandRemainder b m N ν t g H) φ xs) (refLaw b m N ν t) ∧
        |refAvgDeriv b m N ν t k (expandRemainder b m N ν t g H) xs| ≤
          (1 + 2 * D) * ε * env ρ 1 xs := by
  obtain ⟨⟨_, _, hH, _, _, h2⟩, hν, h4, h6, _, _, _⟩ := hc
  let V := expandRemainder b m N ν t g H
  let μ := refLaw b m N ν t
  let _ : IsProbabilityMeasure μ := refLaw_probability
  have he (k : ℕ) (hk : k ∈ ({2, 4, 6} : Finset ℕ)) (xs : Fin k → TorusSite N) :
      (fun φ => derivEntry k V φ xs) = fun φ =>
        derivEntry k H φ xs - derivEntry k (refQuad b m N ν t) φ xs -
          derivEntry k (quarticPart b m N ν t g) φ xs := by
    have hk' : k = 2 ∨ k = 4 ∨ k = 6 := by simpa using hk
    funext φ
    exact remainder_entry hH (by omega) (by omega) φ xs
  have hε' : ε ≤ (1 + 2 * D) * ε :=
    le_mul_of_one_le_left hε (by linarith only [hD])
  intro k hk hk8 hkEven xs
  have hs : k = 2 ∨ k = 4 ∨ k = 6 := by obtain ⟨j, hj⟩ := hkEven; omega
  rcases hs with rfl | rfl | rfl
  · have hxs : xs = ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
    let x := xs 0
    let y := xs 1
    let Q := fun φ => derivEntry 2 (quarticPart b m N ν t g) φ xs
    obtain ⟨hiQ, haQ⟩ := centered_quartic_avg (g := g) hS xs
    change Integrable Q μ at hiQ
    change (∫ φ, Q φ ∂μ) = 0 at haQ
    have hiH := h2 ν hν xs
    have hiC : Integrable (fun _ : TorusField N => (refCov b m N ν t)⁻¹ x y) μ := integrable_const _
    have hiHC : Integrable (fun φ => derivEntry 2 H φ xs - (refCov b m N ν t)⁻¹ x y) μ := hiH.sub hiC
    have hsplit : (fun φ => derivEntry 2 V φ xs) = fun φ =>
        derivEntry 2 H φ xs - (refCov b m N ν t)⁻¹ x y - Q φ := by
      rw [he 2 (by simp)]
      simp only [refQuad_entry_two hS, x, y, Q]
    refine ⟨hsplit ▸ hiHC.sub hiQ, ?_⟩
    unfold refAvgDeriv
    rw [hsplit, integral_sub hiHC hiQ, integral_sub hiH hiC, haQ, integral_const,
      probReal_univ, one_smul, sub_zero]
    have hkey : ((∫ φ, derivEntry 2 H φ xs ∂μ) - (refCov b m N ν t)⁻¹ x y) =
        coordF2 b m N t H ν r x y + ν * r * refInvDerivT b m N ν t x y := by
      rw [show (∫ φ, derivEntry 2 H φ xs ∂μ) = refAvgHessian b m N ν t H x y by
        unfold refAvgHessian hessian; rw [hxs]; rfl]
      simp only [coordF2, coordB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hkey]
    have hF2 : |coordF2 b m N t H ν r x y| ≤ ε * env ρ 1 xs := by
      have hh := (single_le_sum (f := fun z => Real.exp (ρ * torusDist x z) * |coordF2 b m N t H ν r x z|)
        (fun _ _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (mem_univ y)).trans (hrem.2.1 x)
      have hh' : |coordF2 b m N t H ν r x y| ≤ ε / Real.exp (ρ * torusDist x y) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])
      rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hh'
      refine hh'.trans (mul_le_mul_of_nonneg_left ?_ hε)
      rw [hxs]
      exact matrix_decay_env ρ x y
    have hmass : |ν * r * refInvDerivT b m N ν t x y| ≤ 2 * ε * (D * env ρ 1 xs) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hν.1] : 0 ≤ ν)]
      refine mul_le_mul (mul_le_mul hν.2 hr (abs_nonneg _) (by norm_num)) ((hd _ _).trans ?_)
        (abs_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hD
      rw [hxs]
      exact matrix_decay_env ρ x y
    exact (abs_add_le ..).trans ((add_le_add hF2 hmass).trans_eq (by ring))
  · have hsplit : (fun φ => derivEntry 4 V φ xs) = fun φ =>
        derivEntry 4 H φ xs - 6 * ν ^ 2 * g * quarticProfile b m N ν t xs := by
      rw [he 4 (by simp)]
      simp only [refQuad_entry_high (by omega : 3 ≤ 4), quartic_entry_four, sub_zero]
    have hi := h4 xs
    refine ⟨hsplit ▸ hi.sub (integrable_const _), ?_⟩
    unfold refAvgDeriv
    rw [hsplit, integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact (hrem.2.2.1 xs).trans (mul_le_mul_of_nonneg_right hε' (convex_env_nonneg _ _))
  · have hsplit : (fun φ => derivEntry 6 V φ xs) = fun φ => derivEntry 6 H φ xs := by
      rw [he 6 (by simp)]
      simp only [refQuad_entry_high (by omega : 3 ≤ 6), quartic_entry_high (by omega : 4 < 6), sub_zero]
    refine ⟨hsplit ▸ h6 xs, ?_⟩
    unfold refAvgDeriv
    rw [hsplit]
    exact (hrem.2.2.2.1 xs).trans (mul_le_mul_of_nonneg_right hε' (convex_env_nonneg _ _))

end Phi44.Proofs.Expand
