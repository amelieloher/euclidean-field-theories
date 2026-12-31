module

public import SigmaModel.Proofs.Drift.FiniteConditional.Calculus
public import SigmaModel.Proofs.Drift.FiniteConditional.Weighted
public import SigmaModel.Proofs.Drift.FiniteConditional.Moments

/-! # DriftFiniteConditional, L2219–2236 and L2257–2263.
Conditional cumulants, followed by integration over the pinned output reference. -/

public section

open Filter MeasureTheory MvPolynomial
open scoped Topology

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

theorem conditional_coefficients {ι : Type} [Fintype ι] [DecidableEq ι]
    (C' : Matrix ι ι ℝ) {q r s : ℝ → (ι → ℝ) → ℝ}
    (hq : PolyPath 2 q) (hr : PolyPath 2 r) (hs : PolyPath 2 s)
    (hsmall : SmallExponent q) (hzero : ∀ z, q 0 z = 0)
    {k a b : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0) (ha : ContDiffAt ℝ 2 a 0)
    (hb : ContDiffAt ℝ 2 b 0) (hk0 : k 0 = 0)
    (he : ∀ᶠ t in 𝓝 0,
      (∫ z, Real.exp (-q t z) * (1 - t * r t z + t ^ 2 * (r t z ^ 2 / 2 - s t z))
        ∂Bg.gaussianCoords 0 C') =
      Real.exp (-k t) * (1 - t * a t + t ^ 2 * (a t ^ 2 / 2 - b t))) :
    let W (j : ℕ) (z : ι → ℝ) := driftFiniteCoeff j
      (fun t => q t z + t * r t z + t ^ 2 * s t z)
    let V (t : ℝ) := k t + t * a t + t ^ 2 * b t
    (∫ z, W 1 z ∂Bg.gaussianCoords 0 C') = driftFiniteCoeff 1 V ∧
      (∫ z, W 2 z ∂Bg.gaussianCoords 0 C') -
        ((∫ z, W 1 z ^ 2 ∂Bg.gaussianCoords 0 C') -
          (∫ z, W 1 z ∂Bg.gaussianCoords 0 C') ^ 2) / 2 = driftFiniteCoeff 2 V := by
  intro W V
  let μ := Bg.gaussianCoords 0 C'
  let p (t : ℝ) (z : ι → ℝ) := 1 - t * r t z + t ^ 2 * (r t z ^ 2 / 2 - s t z)
  let I (t : ℝ) := ∫ z, Real.exp (-q t z) * p t z ∂μ
  let J (t : ℝ) := Real.exp (-k t) * (1 - t * a t + t ^ 2 * (a t ^ 2 / 2 - b t))
  have htime := PolyPath.scalar (ι := ι) (n := 2) (fun t : ℝ => t) contDiffAt_id
  have hp : PolyPath 2 p :=
    ((PolyPath.const 1).sub (htime.mul hr)).add
      ((htime.pow 2).mul (((hr.pow 2).div_const 2).sub hs))
  have hact := (hq.add (htime.mul hr)).add ((htime.pow 2).mul hs)
  obtain ⟨p₁, hp₁⟩ := hact.coeff_polynomial 1 (Or.inl rfl)
  obtain ⟨p₂, hp₂⟩ := hact.coeff_polynomial 2 (Or.inr rfl)
  have hi₂ : Integrable (W 2) μ := (Bg.WickStep.integrableEval C' p₂).congr
    (Eventually.of_forall fun z => (hp₂ z).symm)
  have hi₁₂ : Integrable (fun z => W 1 z ^ 2) μ :=
    (Bg.WickStep.integrableEval C' (p₁ ^ 2)).congr
      (Eventually.of_forall fun z => by simp only [map_pow, W, hp₁])
  have hjet := weighted_jet C' hq hp hsmall
  have hc (j : ℕ) (hj : j = 1 ∨ j = 2) :
      driftFiniteCoeff j I = ∫ z, driftFiniteCoeff j (fun t => Real.exp (-q t z) * p t z) ∂μ := by
    unfold driftFiniteCoeff
    rw [hjet j hj, integral_div]
  have hpt (z : ι → ℝ) :=
    truncated_coeff (hq.smooth z) (hr.smooth z) (hs.smooth z) (hzero z)
  have hi₁ : driftFiniteCoeff 1 I = -(∫ z, W 1 z ∂μ) := by
    rw [hc 1 (Or.inl rfl), ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun z => (hpt z).1)
  have hi₂' : driftFiniteCoeff 2 I = (∫ z, W 1 z ^ 2 ∂μ) / 2 - ∫ z, W 2 z ∂μ := by
    rw [hc 2 (Or.inr rfl), ← integral_div, ← integral_sub (hi₁₂.div_const 2) hi₂]
    exact integral_congr_ae (ae_of_all _ fun z => (hpt z).2)
  have hij : I =ᶠ[𝓝 0] J := he
  obtain ⟨hj₁, hj₂⟩ := truncated_coeff hk ha hb hk0
  change driftFiniteCoeff 1 J = -driftFiniteCoeff 1 V at hj₁
  change driftFiniteCoeff 2 J = (driftFiniteCoeff 1 V) ^ 2 / 2 -
    driftFiniteCoeff 2 V at hj₂
  rw [← coeff_congr hij 1, hi₁] at hj₁
  rw [← coeff_congr hij 2, hi₂'] at hj₂
  have h₁ : (∫ z, W 1 z ∂μ) = driftFiniteCoeff 1 V := by linarith
  refine ⟨h₁, ?_⟩
  change (∫ z, W 2 z ∂μ) - ((∫ z, W 1 z ^ 2 ∂μ) -
    (∫ z, W 1 z ∂μ) ^ 2) / 2 = _
  rw [h₁]
  linarith

/-- The mean of a centered square, in terms of the raw second moment. -/
theorem centered_square {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (f : E → ℝ) (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) :
    let a := ∫ x, f x ∂μ
    (∫ x, (f x - a) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - a ^ 2 := by
  intro a
  simp_rw [sub_sq]
  have hc := (hf.const_mul 2).mul_const a
  have hi : Integrable (fun x => f x ^ 2 - 2 * f x * a) μ := hf₂.sub hc
  rw [integral_add hi (integrable_const _), integral_sub hf₂ hc,
    integral_mul_const, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  change _ - 2 * a * a + a ^ 2 = _ - a ^ 2
  ring

/-- Fubini and the conditional variance formula, with the scalar coefficients exposed. -/
theorem integrate_conditional {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W₁ W₂ : E × F → ℝ) (A₁ A₂ : E → ℝ) (c₁ c₂ : ℝ)
    (hi₁ : Integrable W₁ (μ.prod ν)) (hi₂ : Integrable W₂ (μ.prod ν))
    (hi₁₂ : Integrable (fun z => W₁ z ^ 2) (μ.prod ν))
    (hm₂ : Integrable (fun x => (∫ y, W₁ (x, y) ∂ν) ^ 2) μ)
    (h₁ : ∀ x, (∫ y, W₁ (x, y) ∂ν) = A₁ x + c₁)
    (h₂ : ∀ x, (∫ y, W₂ (x, y) ∂ν) -
      ((∫ y, W₁ (x, y) ^ 2 ∂ν) - (∫ y, W₁ (x, y) ∂ν) ^ 2) / 2 = A₂ x + c₂) :
    let B := driftFiniteLogCoeffs (μ.prod ν) W₁ W₂
    let B' := driftFiniteLogCoeffs μ A₁ A₂
    B.1 = B'.1 - c₁ ∧ B.2 = B'.2 - c₂ := by
  let m (x : E) := ∫ y, W₁ (x, y) ∂ν
  let b (x : E) := (∫ y, W₂ (x, y) ∂ν) -
    ((∫ y, W₁ (x, y) ^ 2 ∂ν) - m x ^ 2) / 2
  have hm : Integrable m μ := hi₁.integral_prod_left
  have hb : Integrable b μ := hi₂.integral_prod_left.sub
    ((hi₁₂.integral_prod_left.sub hm₂).div_const 2)
  have ha₁ : A₁ = fun x => m x - c₁ := funext fun x => by
    change A₁ x = (∫ y, W₁ (x,y) ∂ν) - c₁
    linarith [h₁ x]
  have ha₂ : A₂ = fun x => b x - c₂ := funext fun x => by
    change A₂ x = (∫ y, W₂ (x,y) ∂ν) -
      ((∫ y, W₁ (x,y) ^ 2 ∂ν) - m x ^ 2) / 2 - c₂
    linarith [h₂ x]
  have hm_sq (x : E) : (m x - c₁) ^ 2 = m x ^ 2 - (2 * c₁) * m x + c₁ ^ 2 := by ring
  have hmeansq : (∫ x, (m x - c₁) ^ 2 ∂μ) =
      (∫ x, m x ^ 2 ∂μ) - 2 * c₁ * (∫ x, m x ∂μ) + c₁ ^ 2 := by
    simp only [hm_sq]
    have hm₂' : Integrable (fun x => m x ^ 2) μ := hm₂
    have hi : Integrable (fun x => m x ^ 2 - 2 * c₁ * m x) μ := hm₂'.sub (hm.const_mul _)
    rw [integral_add hi (integrable_const _),
      integral_sub hm₂' (hm.const_mul _), integral_const_mul]
    simp
  have hmean : (∫ x, m x - c₁ ∂μ) = (∫ x, m x ∂μ) - c₁ := by
    rw [integral_sub hm (integrable_const _)]
    simp
  have hb' : (∫ x, b x - c₂ ∂μ) =
      (∫ z, W₂ z ∂μ.prod ν) -
        ((∫ z, W₁ z ^ 2 ∂μ.prod ν) - ∫ x, m x ^ 2 ∂μ) / 2 - c₂ := by
    rw [integral_sub hb (integrable_const _)]
    simp only [b, integral_const, probReal_univ, one_smul]
    have hi₂' : Integrable (fun x => ∫ y, W₂ (x,y) ∂ν) μ := hi₂.integral_prod_left
    have hi₁₂' : Integrable (fun x => ∫ y, W₁ (x,y) ^ 2 ∂ν) μ := hi₁₂.integral_prod_left
    have hm₂' : Integrable (fun x => m x ^ 2) μ := hm₂
    have hdiff : Integrable (fun x => (∫ y, W₁ (x,y) ^ 2 ∂ν) - m x ^ 2) μ :=
      hi₁₂'.sub hm₂'
    rw [integral_sub hi₂' (hdiff.div_const 2), integral_div,
      integral_sub hi₁₂' hm₂',
      ← integral_prod _ hi₂, ← integral_prod _ hi₁₂]
  have hmean' : (∫ z, W₁ z ∂μ.prod ν) = ∫ x, m x ∂μ := integral_prod _ hi₁
  simp only [driftFiniteLogCoeffs, ha₁, ha₂, hmean, hmeansq, hb', hmean']
  constructor <;> ring

end

end SigmaModel.DriftFiniteConditionalAux
