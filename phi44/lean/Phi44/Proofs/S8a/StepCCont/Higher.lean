module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepCCont.Polynomial
import Phi44.Proofs.S8a.StepCCont.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The higher derivatives in the second-order expansion -/

open MeasureTheory Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν t r g : ℝ} {H : TorusField (b * N) → ℝ}

/-- The derivatives above order four contain only the transported residual,
the Wick variance, and the error (paper lines 2033 and 2100–2103). -/
public theorem stepCCont_high_expansion {k : ℕ} (hk : 4 < k)
    (z : TorusField N) (xs : Fin k → TorusSite N) :
    let t' := (b : ℝ)^2 * t
    let V := stepV b m (b * N) ν t H
    let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z
    let V₄ := quarticPart b m (b * N) ν t g
    let R := stepVr b m (b * N) ν t r g H
    let μ₀ := fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z
    let U := fun z : TorusField N => ∫ φ, V φ ∂μ₀ z
    let Uᵣ := fun z : TorusField N => ∫ φ, R φ ∂μ₀ z
    let W := fun z : TorusField N => jointCumulant (μ₀ z) ![V₄, V₄]
    let E := fun z : TorusField N => rgStep b N H z - refQuad b (m + 1) N ν t' z - U z + 1 / 2 * W z
    (∀ z, Integrable V₂ (μ₀ z) ∧ Integrable V₄ (μ₀ z) ∧ Integrable R (μ₀ z)) →
    (∃ c : ℝ, ∀ z, ∫ φ, V₂ φ ∂μ₀ z =
        1 / 2 * (b : ℝ)^2 * ν * r * (z ⬝ᵥ (refInvDerivT b (m + 1) N ν t' *ᵥ z)) + c) →
    (∃ c : ℝ, ∀ z, ∫ φ, V₄ φ ∂μ₀ z = quarticPart b (m + 1) N ν t' g z + c) →
    ContDiff ℝ k Uᵣ → ContDiff ℝ k W → ContDiff ℝ k E →
    derivEntry k (rgStep b N H) z xs =
      derivEntry k Uᵣ z xs - 1 / 2 * derivEntry k W z xs + derivEntry k E z xs := by
  intro t' V V₂ V₄ R μ₀ U Uᵣ W E hi h₂ h₄ hR hW hE
  obtain ⟨c₂, h₂⟩ := h₂
  obtain ⟨c₄, h₄⟩ := h₄
  let Q := refQuad b (m + 1) N ν t'
  let Qₘ := massQuad b (m + 1) N ν t'
  let Q₄ := quarticPart b (m + 1) N ν t' g
  let a := (b : ℝ)^2 * ν * r
  have hsum : V = fun y => V₂ y + V₄ y + R y := by
    funext y
    have hz : massQuad b m (b * N) ν t 0 = 0 := by
      simp only [massQuad, mulVec_zero, dotProduct_zero, mul_zero]
    simp only [V, V₂, V₄, R, stepV, stepVr, expandRemainder, hz, mul_zero, sub_zero]
    ring
  have hU (y : TorusField N) : U y = (a • Qₘ y + c₂) + (Q₄ y + c₄) + Uᵣ y := by
    change (∫ φ, V φ ∂μ₀ y) = _
    rw [hsum]
    obtain ⟨hi2, hi4, hiR⟩ := hi y
    have ha := integral_add (hi2.add hi4) hiR
    have hb := integral_add hi2 hi4
    simp only [Pi.add_apply] at ha hb
    rw [ha, hb, h₂ y, h₄ y]
    simp only [a, Qₘ, Q₄, massQuad, smul_eq_mul]
    ring
  have hEq : rgStep b N H = fun y =>
      ((Q y + (a • Qₘ y + c₂)) + (Q₄ y + c₄)) + Uᵣ y - (1 / 2 : ℝ) • W y + E y := by
    funext y
    change rgStep b N H y = ((Q y + (a • Qₘ y + c₂)) + (Q₄ y + c₄)) +
      Uᵣ y - (1 / 2 : ℝ) • W y + (rgStep b N H y - Q y - U y + 1 / 2 * W y)
    rw [hU, smul_eq_mul]
    ring
  have hQ : ContDiff ℝ k Q :=
    (stepCCont_quadratic_smooth ((refCov b (m + 1) N ν t')⁻¹)).of_le (by simp)
  have hQm : ContDiff ℝ k Qₘ :=
    (stepCCont_quadratic_smooth (refInvDerivT b (m + 1) N ν t')).of_le (by simp)
  have hQ4 : ContDiff ℝ k Q₄ := stepCCont_quartic_smooth.of_le (by simp)
  have hQ₂ := (hQm.const_smul a).add (contDiff_const (c := c₂))
  have hQ₄ := hQ4.add (contDiff_const (c := c₄))
  have hA := ((hQ.add hQ₂).add hQ₄).add hR
  have hW' := hW.const_smul (1 / 2 : ℝ)
  have hq0 : iteratedFDeriv ℝ k Q z = 0 :=
    stepCCont_quad_deriv_zero (by omega) _ z
  have hm0 : iteratedFDeriv ℝ k Qₘ z = 0 :=
    stepCCont_quad_deriv_zero (by omega) _ z
  have hf0 : iteratedFDeriv ℝ k Q₄ z = 0 := stepCCont_quartic_deriv_zero hk z
  have hk0 : k ≠ 0 := by omega
  unfold derivEntry
  rw [hEq, fun_iteratedFDeriv_add_apply (hA.sub hW').contDiffAt hE.contDiffAt,
    fun_iteratedFDeriv_sub_apply hA.contDiffAt hW'.contDiffAt,
    fun_iteratedFDeriv_add_apply ((hQ.add hQ₂).add hQ₄).contDiffAt hR.contDiffAt,
    fun_iteratedFDeriv_add_apply (hQ.add hQ₂).contDiffAt hQ₄.contDiffAt,
    fun_iteratedFDeriv_add_apply hQ.contDiffAt hQ₂.contDiffAt,
    fun_iteratedFDeriv_add_apply (hQm.const_smul a).contDiffAt (contDiffAt_const (c := c₂)),
    fun_iteratedFDeriv_add_apply hQ4.contDiffAt (contDiffAt_const (c := c₄)),
    iteratedFDeriv_const_smul_apply' hQm.contDiffAt,
    iteratedFDeriv_const_smul_apply' hW.contDiffAt, hq0, hm0, hf0]
  have hconst (c : ℝ) : iteratedFDeriv ℝ k (fun _ : TorusField N => c) z = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hk0)
    rw [Nat.add_comm 1 j, iteratedFDeriv_succ_const, Pi.zero_apply]
  simp only [hconst, smul_zero, zero_add, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul]

end Phi44.Proofs
