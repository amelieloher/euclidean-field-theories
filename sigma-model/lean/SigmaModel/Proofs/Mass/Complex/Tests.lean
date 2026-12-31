module

public import SigmaModel.Statements.Mass.Complex
import SigmaModel.Proofs.Mass.Sides.Transfer
import SigmaModel.Proofs.Mass.Witness.Closed.MassPlane
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex tests from real tests (L6590-L6593, L6210)

For the covariance, multiply `G` by a phase so that `Cov(F,G) ≥ 0`, split into real and imaginary
parts and apply Cauchy-Schwarz in the plane; the constant stays one. For the norms, `F` and `|F|`
have the same norms.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace SigmaModel.MassComplex

private theorem sqrt_add_sqrt {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : √(a * c) + √(b * d) ≤ √((a + b) * (c + d)) := by
  apply Real.le_sqrt_of_sq_le
  have h : √(a * c) * √(b * d) = √(a * d) * √(b * c) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hc), ← Real.sqrt_mul (mul_nonneg ha hd)]
    ring_nf
  have h' := two_mul_le_add_sq (√(a * d)) (√(b * c))
  rw [Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hb hc)] at h'
  rw [add_sq, Real.sq_sqrt (mul_nonneg ha hc), Real.sq_sqrt (mul_nonneg hb hd)]
  linear_combination h' + 2 * h

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F G : Ω → ℂ}

private theorem integral_re' (hF : MemLp F 2 μ) : ∫ q, (F q).re ∂μ = (∫ q, F q ∂μ).re :=
  integral_re (hF.integrable one_le_two)

private theorem integral_im' (hF : MemLp F 2 μ) : ∫ q, (F q).im ∂μ = (∫ q, F q ∂μ).im :=
  integral_im (hF.integrable one_le_two)

private theorem variance_parts (hF : MemLp F 2 μ) :
    massVarC F μ = variance (fun q => (F q).re) μ + variance (fun q => (F q).im) μ := by
  have h1 : MemLp (fun q => (F q).re) 2 μ := hF.re
  have h2 : MemLp (fun q => (F q).im) 2 μ := hF.im
  rw [variance_eq_integral h1.aemeasurable, variance_eq_integral h2.aemeasurable,
    integral_re' hF, integral_im' hF, ← integral_add]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change ‖F q - ∫ p, F p ∂μ‖ ^ 2 = _
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  · exact (h1.sub (memLp_const _)).integrable_sq
  · exact (h2.sub (memLp_const _)).integrable_sq

private theorem cov_integrable (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun q => conj (F q - ∫ p, F p ∂μ) * (G q - ∫ p, G p ∂μ)) μ := by
  have h1 : MemLp (fun q => F q - ∫ p, F p ∂μ) 2 μ := hF.sub (memLp_const _)
  have h2 : MemLp (fun q => G q - ∫ p, G p ∂μ) 2 μ := hG.sub (memLp_const _)
  exact (MemLp.star h1).integrable_mul h2

private theorem cov_re (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (massCovC F G μ).re = covariance (fun q => (F q).re) (fun q => (G q).re) μ +
      covariance (fun q => (F q).im) (fun q => (G q).im) μ := by
  have h1 : MemLp (fun q => (F q).re) 2 μ := hF.re
  have h2 : MemLp (fun q => (F q).im) 2 μ := hF.im
  have h3 : MemLp (fun q => (G q).re) 2 μ := hG.re
  have h4 : MemLp (fun q => (G q).im) 2 μ := hG.im
  have hre : (∫ q, conj (F q - ∫ p, F p ∂μ) * (G q - ∫ p, G p ∂μ) ∂μ).re =
      ∫ q, (conj (F q - ∫ p, F p ∂μ) * (G q - ∫ p, G p ∂μ)).re ∂μ :=
    (integral_re (cov_integrable hF hG)).symm
  unfold massCovC covariance
  rw [hre, integral_re' hF, integral_re' hG, integral_im' hF, integral_im' hG,
    ← integral_add]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      neg_mul, sub_neg_eq_add]
  · exact (h1.sub (memLp_const _)).integrable_mul (h3.sub (memLp_const _))
  · exact (h2.sub (memLp_const _)).integrable_mul (h4.sub (memLp_const _))

omit [IsProbabilityMeasure μ] in
private theorem cov_smul (u : ℂ) : massCovC F (fun q => u * G q) μ = u * massCovC F G μ := by
  unfold massCovC
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [integral_const_mul]
  ring

omit [IsProbabilityMeasure μ] in
private theorem var_smul {u : ℂ} (hu : ‖u‖ = 1) :
    massVarC (fun q => u * G q) μ = massVarC G μ := by
  unfold massVarC
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [integral_const_mul, ← mul_sub, norm_mul, hu, one_mul]

end

/-- The real slab bound gives the complex one, for any sectors compatible with real and imaginary
parts and with constant factors. -/
private theorem slab_complex {n : ℕ} {μ : Measure (Config (Site 0 0) n)} [IsProbabilityMeasure μ]
    {sector : (Config (Site 0 0) n → ℝ) → Prop} {sectorC : (Config (Site 0 0) n → ℂ) → Prop}
    (hre : ∀ F, sectorC F → sector fun q => (F q).re)
    (him : ∀ F, sectorC F → sector fun q => (F q).im)
    (hmul : ∀ (u : ℂ) F, sectorC F → sectorC fun q => u * F q)
    {m : ℝ} (h : MassSlabBound μ sector m) : MassSlabBoundC μ sectorC m := by
  intro t ht F G hF hG sF sG dF dG
  set e := Real.exp (-(t * m)) with he
  by_cases hz : massCovC F G μ = 0
  · rw [hz, norm_zero]
    positivity
  let u : ℂ := conj (massCovC F G μ) / ‖massCovC F G μ‖
  have hn : ‖massCovC F G μ‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hn]
  let H := fun q => u * G q
  have hH : MemLp H 2 μ := hG.const_mul u
  have hcov : (massCovC F H μ).re = ‖massCovC F G μ‖ := by
    have hc : massCovC F H μ = (‖massCovC F G μ‖ : ℂ) := by
      change massCovC F (fun q => u * G q) μ = _
      rw [cov_smul, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, pow_two, mul_div_assoc, div_self (Complex.ofReal_ne_zero.mpr hn),
        mul_one]
    rw [hc, Complex.ofReal_re]
  have dH : MassSupportedC μ {x | t ≤ (coordInt x.1 : ℝ)} H := by
    obtain ⟨f, hf, hfe⟩ := dG
    exact ⟨fun q => u * f q, measurable_const.mul hf, hfe.mono fun q hq => congrArg (u * ·) hq⟩
  have part (A : Set (Site 0 0)) (K : Config (Site 0 0) n → ℂ) (dK : MassSupportedC μ A K) :
      MassSupportedAE μ A (fun q => (K q).re) ∧ MassSupportedAE μ A (fun q => (K q).im) := by
    obtain ⟨f, hf, hfe⟩ := dK
    exact ⟨⟨fun q => (f q).re, Complex.measurable_re.comp hf,
        hfe.mono fun q hq => congrArg Complex.re hq⟩,
      ⟨fun q => (f q).im, Complex.measurable_im.comp hf,
        hfe.mono fun q hq => congrArg Complex.im hq⟩⟩
  have sH : sectorC H := hmul u G sG
  have hr := h t ht _ _ hF.re hH.re (hre F sF) (hre H sH) (part _ F dF).1 (part _ H dH).1
  have hi := h t ht _ _ hF.im hH.im (him F sF) (him H sH) (part _ F dF).2 (part _ H dH).2
  calc ‖massCovC F G μ‖ = (massCovC F H μ).re := hcov.symm
    _ = _ := cov_re hF hH
    _ ≤ e * √(variance (fun q => (F q).re) μ * variance (fun q => (H q).re) μ) +
        e * √(variance (fun q => (F q).im) μ * variance (fun q => (H q).im) μ) :=
      add_le_add ((le_abs_self _).trans hr) ((le_abs_self _).trans hi)
    _ ≤ e * √(massVarC F μ * massVarC H μ) := by
      rw [← mul_add, variance_parts hF, variance_parts hH]
      exact mul_le_mul_of_nonneg_left (sqrt_add_sqrt (variance_nonneg _ _) (variance_nonneg _ _)
        (variance_nonneg _ _) (variance_nonneg _ _)) (Real.exp_pos _).le
    _ = e * √(massVarC F μ * massVarC G μ) := by
      rw [show massVarC H μ = massVarC G μ from var_smul hu]

end SigmaModel.MassComplex

namespace SigmaModel

theorem MassPlaneComplex.proof : MassPlaneComplex.Stmt := by
  intro n hn
  obtain ⟨c, C, β₀, hc, hC, hβ, h⟩ := MassPlane.proof n hn
  refine ⟨c, C, β₀, hc, hC, hβ, fun β hb μ hμ => ?_⟩
  obtain ⟨mA, mI, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h β hb μ hμ
  have : IsProbabilityMeasure μ.1 := μ.2
  refine ⟨mA, mI, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · exact MassComplex.slab_complex (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ => trivial) h7
  · exact MassComplex.slab_complex
      (fun F hF g => (hF g).mono fun _ hq => congrArg Complex.re hq)
      (fun F hF g => (hF g).mono fun _ hq => congrArg Complex.im hq)
      (fun u F hF g => (hF g).mono fun _ hq => congrArg (u * ·) hq) h8

theorem MassSidesComplex.proof : MassSidesComplex.Stmt := by
  intro C₀ h₀
  obtain ⟨C, hC, h⟩ := MassSides.proof C₀ h₀
  refine ⟨C, hC, fun n hn β pr hβ hp R P _ _ hR hP hd h1 h2 hw a s hs F hF p hp1 => ?_⟩
  have hr := h n hn β pr hβ hp R P hR hP hd h1 h2 hw a s hs (fun x => ‖F x‖) hF.norm p hp1
  have he (T : ℕ) (e : ENNReal) (ν : Measure (Config (Site T T) n)) :
      eLpNorm (massRead (t := T) (w := T) Subtype.val fun x : Config (square a s) n => ‖F x‖) e
        ν = eLpNorm (massRead (t := T) (w := T) Subtype.val F) e ν := by
    have hm : Measurable (massRead (t := T) (w := T) (n := n) Subtype.val F) :=
      hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
    exact eLpNorm_norm (massRead (t := T) (w := T) Subtype.val F) hm.aestronglyMeasurable
  simp only [he] at hr
  exact hr

end SigmaModel
