module

public import Phi44.Statements.S8a.Interp
public import Phi44.Proofs.S8a.StepB.Jets
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The averaged fourth derivative in the second-order expansion (paper lines 2054–2055) -/

open MeasureTheory Matrix ProbabilityTheory
open scoped ContDiff

namespace Phi44.Proofs.StepB

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r gm : ℝ} {H : TorusField (b * N) → ℝ}

private theorem polynomial_smooth {I : Type*} [Fintype I] (p : MvPolynomial I ℝ) :
    ContDiff ℝ ∞ (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (contDiff_const (c := a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X, ContinuousLinearMap.proj_apply] using
      (hp.mul (ContinuousLinearMap.proj i).contDiff)

public theorem residual_average (hH : ContDiff ℝ 8 H)
    (hi : ∀ xs, Integrable (fun φ => derivEntry 4 H φ xs) (refLaw b m (b * N) ν t)) :
    refAvgDeriv b m (b * N) ν t 4 (stepVr b m (b * N) ν t r gm H) =
      coordF4 b m (b * N) t H ν gm := by
  let μ := refLaw b m (b * N) ν t
  let : IsProbabilityMeasure μ := by
    unfold μ refLaw
    exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance
  funext xs
  simp only [refAvgDeriv, coordF4, residual_entry (by decide : 3 ≤ 4) (by decide : 4 ≤ 8) hH,
    quartic_entry_four]
  exact (integral_sub (hi xs) (integrable_const _)).trans (by rw [integral_const, probReal_univ, one_smul])

public theorem expand_four (hH : ContDiff ℝ 8 H) :
    let T := (b : ℝ)^2 * t
    let V := stepV b m (b * N) ν t H
    let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z
    let V₄ := quarticPart b m (b * N) ν t gm
    let R := stepVr b m (b * N) ν t r gm H
    let μ₀ := fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z
    let U := fun z : TorusField N => ∫ φ, V φ ∂μ₀ z
    let Uᵣ := fun z : TorusField N => ∫ φ, R φ ∂μ₀ z
    let W := fun z : TorusField N => jointCumulant (μ₀ z) ![V₄, V₄]
    let E := fun z : TorusField N => rgStep b N H z - refQuad b (m + 1) N ν T z - U z + 1 / 2 * W z
    let μ := refLaw b (m + 1) N ν T
    (∀ z, Integrable V₂ (μ₀ z) ∧ Integrable V₄ (μ₀ z) ∧ Integrable R (μ₀ z)) →
    (∃ c : ℝ, ∀ z, ∫ φ, V₂ φ ∂μ₀ z =
        1 / 2 * (b : ℝ)^2 * ν * r * (z ⬝ᵥ (refInvDerivT b (m + 1) N ν T *ᵥ z)) + c) →
    (∃ c : ℝ, ∀ z, ∫ φ, V₄ φ ∂μ₀ z = quarticPart b (m + 1) N ν T gm z + c) →
    (∃ p : MvPolynomial (TorusSite N) ℝ, ∀ z, W z = MvPolynomial.eval z p) →
    ContDiff ℝ 4 Uᵣ → ContDiff ℝ 4 E →
    (∀ xs, Integrable (fun z => derivEntry 4 Uᵣ z xs) μ ∧
      ∫ z, derivEntry 4 Uᵣ z xs ∂μ =
        contractJ b m N ν t (refAvgDeriv b m (b * N) ν t 4 R) xs) →
    (∀ xs, Integrable (fun z => derivEntry 4 W z xs) μ ∧
      ∫ z, derivEntry 4 W z xs ∂μ = ν ^ 4 * gm ^ 2 * (-2 * stepN b m N ν t xs)) →
    (∀ xs, Integrable (fun z => derivEntry 4 E z xs) μ) →
    (∀ xs, Integrable (fun z => derivEntry 4 H z xs) (refLaw b m (b * N) ν t)) →
    ∀ xs, refAvgDeriv b (m + 1) N ν T 4 (rgStep b N H) xs =
      6 * ν ^ 2 * gm * quarticProfile b (m + 1) N ν T xs +
      contractJ b m N ν t (coordF4 b m (b * N) t H ν gm) xs +
      ν ^ 4 * gm ^ 2 * stepN b m N ν t xs + refAvgDeriv b (m + 1) N ν T 4 E xs := by
  intro T V V₂ V₄ R μ₀ U Uᵣ W E μ hi h₂ h₄ hpoly hR hE hUi hWi hEi hHi xs
  obtain ⟨c₂, h₂⟩ := h₂
  obtain ⟨c₄, h₄⟩ := h₄
  obtain ⟨p, hp⟩ := hpoly
  have hW : ContDiff ℝ 4 W := (funext hp).symm ▸ contDiff_infty.mp (polynomial_smooth p) 4
  let Q := refQuad b (m + 1) N ν T
  let Qₘ := massQuad b (m + 1) N ν T
  let Q₄ := quarticPart b (m + 1) N ν T gm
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
  have hpoint (z : TorusField N) :
      derivEntry 4 (rgStep b N H) z xs =
        6 * ν ^ 2 * gm * quarticProfile b (m + 1) N ν T xs +
        derivEntry 4 Uᵣ z xs - 1 / 2 * derivEntry 4 W z xs + derivEntry 4 E z xs := by
    have hQ : ContDiff ℝ 4 Q := contDiff_infty.mp refQuad_smooth 4
    have hQm : ContDiff ℝ 4 Qₘ := contDiff_infty.mp (quad_smooth _) 4
    have hQ4 : ContDiff ℝ 4 Q₄ := contDiff_infty.mp quartic_smooth 4
    have hQ₂ := (hQm.const_smul a).add (contDiff_const (c := c₂))
    have hQ₄ := hQ4.add (contDiff_const (c := c₄))
    have hA := ((hQ.add hQ₂).add hQ₄).add hR
    have hW' := hW.const_smul (1 / 2 : ℝ)
    unfold derivEntry
    rw [hEq, fun_iteratedFDeriv_add_apply (hA.sub hW').contDiffAt hE.contDiffAt,
      fun_iteratedFDeriv_sub_apply hA.contDiffAt hW'.contDiffAt,
      fun_iteratedFDeriv_add_apply ((hQ.add hQ₂).add hQ₄).contDiffAt hR.contDiffAt,
      fun_iteratedFDeriv_add_apply (hQ.add hQ₂).contDiffAt hQ₄.contDiffAt,
      fun_iteratedFDeriv_add_apply hQ.contDiffAt hQ₂.contDiffAt,
      fun_iteratedFDeriv_add_apply (hQm.const_smul a).contDiffAt (contDiffAt_const (c := c₂)),
      fun_iteratedFDeriv_add_apply hQ4.contDiffAt (contDiffAt_const (c := c₄)),
      iteratedFDeriv_const_smul_apply' hQm.contDiffAt,
      iteratedFDeriv_const_smul_apply' hW.contDiffAt]
    simp only [iteratedFDeriv_const_of_ne (by decide : 4 ≠ 0), _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul]
    change derivEntry 4 Q z xs + a * derivEntry 4 Qₘ z xs + derivEntry 4 Q₄ z xs +
      derivEntry 4 Uᵣ z xs - 1 / 2 * derivEntry 4 W z xs + derivEntry 4 E z xs = _
    rw [refQuad_entry_high (by decide : 3 ≤ 4), show derivEntry 4 Qₘ z xs = 0 from
      quad_entry_high _ (by decide : 3 ≤ 4) z xs, quartic_entry_four]
    simp only [derivEntry]
    ring
  let : IsProbabilityMeasure μ := by
    unfold μ refLaw
    exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance
  let q := 6 * ν ^ 2 * gm * quarticProfile b (m + 1) N ν T xs
  let U₄ := fun z => derivEntry 4 Uᵣ z xs
  let W₄ := fun z => derivEntry 4 W z xs
  let E₄ := fun z => derivEntry 4 E z xs
  have hq : Integrable (fun _ : TorusField N => q) μ := integrable_const _
  have hu : Integrable U₄ μ := (hUi xs).1
  have hw : Integrable W₄ μ := (hWi xs).1
  have he : Integrable E₄ μ := hEi xs
  have h1 := integral_add ((hq.add hu).sub (hw.const_mul (1 / 2))) he
  have h2 := integral_sub (hq.add hu) (hw.const_mul (1 / 2))
  have h3 := integral_add hq hu
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
  change (∫ z, derivEntry 4 (rgStep b N H) z xs ∂μ) = _
  simp_rw [hpoint]
  change (∫ z, q + U₄ z - 1 / 2 * W₄ z + E₄ z ∂μ) = _
  rw [h1, h2, h3, integral_const, probReal_univ, one_smul, integral_const_mul]
  change q + (∫ z, derivEntry 4 Uᵣ z xs ∂μ) - 1 / 2 * (∫ z, derivEntry 4 W z xs ∂μ) +
    refAvgDeriv b (m + 1) N ν T 4 E xs = _
  rw [(hUi xs).2, (hWi xs).2, residual_average hH hHi]
  dsimp only [q]
  ring

end Phi44.Proofs.StepB
