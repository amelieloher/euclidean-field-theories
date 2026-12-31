module

public import Phi44.Statements.S12.ResponseComparison
import Phi44.Proofs.S1314.Cubic.FormIntegration
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S12.Exist.Wave

/-! Estimates for one interval in the telescope in Step 1, line 4377. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

variable {ι κ : Type} [Fintype κ] {μ : Measure (ι → ℝ)}

theorem field_norm_add {u v : (ι → ℝ) → κ → ℂ}
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) (hv : ∀ x, MemLp (fun φ => v φ x) 2 μ) :
    Real.sqrt (sqNormField μ (fun φ x => u φ x + v φ x)).toReal ≤
      Real.sqrt (sqNormField μ u).toReal + Real.sqrt (sqNormField μ v).toReal := by
  let U := (cubic_vector_memLp hu).toLp (fun φ => WithLp.toLp 2 (u φ))
  let V := (cubic_vector_memLp hv).toLp (fun φ => WithLp.toLp 2 (v φ))
  have huv (x : κ) : MemLp (fun φ => u φ x + v φ x) 2 μ := (hu x).add (hv x)
  rw [← cubic_vector_norm_sq huv, ← cubic_vector_norm_sq hu, ← cubic_vector_norm_sq hv]
  simp only [Real.sqrt_sq (norm_nonneg _)]
  exact norm_add_le U V

theorem field_norm_scale {u : (ι → ℝ) → κ → ℂ} (a : ℂ)
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) :
    Real.sqrt (sqNormField μ (fun φ x => a * u φ x)).toReal =
      ‖a‖ * Real.sqrt (sqNormField μ u).toReal := by
  rw [TwoGrad.sqNormField_const_mul a u hu, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem recent_one_interval {b r R d S a : ℝ} (hb : 1 ≤ b) (hr : 0 < r)
    (hR : r ≤ R) (hband : R ≤ b ^ 2 * r) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hS' : S ≤ (d * r) ^ 2)
    (ha' : a ≤ ((R / r) ^ 2 - 1) * S / r ^ 2) :
    a ≤ b ^ 4 * d ^ 2 ∧ Real.sqrt a + a ≤ 2 * b ^ 4 * d := by
  have hb₀ : 0 ≤ b := by linarith
  have hratio : 1 ≤ R / r := (le_div_iff₀ hr).2 (by simpa using hR)
  have hratio' : R / r ≤ b ^ 2 := (div_le_iff₀ hr).2 hband
  have hr₂ : 0 ≤ (R / r) ^ 2 - 1 := by nlinarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ R / r) hratio' 2
  have ha'' : a ≤ b ^ 4 * d ^ 2 := by
    calc
      _ ≤ ((R / r) ^ 2 - 1) * (d * r) ^ 2 / r ^ 2 :=
        ha'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS' hr₂) (sq_nonneg _))
      _ = ((R / r) ^ 2 - 1) * d ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hsq]) (sq_nonneg _)
  have hroot : Real.sqrt a ≤ b ^ 2 * d := by
    have hh := Real.sqrt_le_sqrt ha''
    rwa [show b ^ 4 * d ^ 2 = (b ^ 2 * d) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hh
  have hd₂ : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hb₂ : b ^ 2 ≤ b ^ 4 := by
    have hh : 1 ≤ b ^ 2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg b)]
  refine ⟨ha'', ?_⟩
  have h₁ := hroot.trans (mul_le_mul_of_nonneg_right hb₂ hd)
  have h₂ := ha''.trans (mul_le_mul_of_nonneg_left hd₂ (pow_nonneg hb₀ _))
  linarith only [h₁, h₂]

end Phi44.Proofs.S12Step
