module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# SpectrumCfc

The form calculus agrees with the continuous calculus of the bounded resolvent (L219–L226).
-/

public section

open Filter
open scoped NNReal Topology

namespace SigmaModel.Bg
open Spectrum

private noncomputable def resolventPoint (r : ℝ≥0) : ResolventInterval :=
  ⟨(1 + (r : ℝ))⁻¹, by positivity, inv_le_one_of_one_le₀ (by have := r.2; simp)⟩

private theorem continuous_resolventPoint : Continuous resolventPoint := by
  apply Continuous.subtype_mk
  exact (continuous_const.add continuous_subtype_val).inv₀ fun r =>
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one r.property)

private theorem pullbackSymbol {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsSymbol (fun r => (h (resolventPoint r) : ℂ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine ⟨Complex.measurable_ofReal.comp ?_, C, fun r => ?_⟩
  · exact ((continuousOn_iff_continuous_domRestrict.mp hh).comp
      continuous_resolventPoint).measurable
  · simpa using hC _ (resolventPoint r).property

private theorem resolventSymbol_eq :
    resolventSymbol 1 = fun r => ((resolventPoint r : ℝ) : ℂ) := by
  funext r
  simp [resolventSymbol, resolventPoint]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsCalculus P)

include hP

private theorem resolventPositive : (P (resolventSymbol 1)).IsPositive := by
  rw [resolventSymbol_eq]
  exact hP.positive _ (pullbackSymbol continuous_id.continuousOn) fun r => by
    simpa using (resolventPoint r).property.1

private theorem resolventSpectrum [Nontrivial E] :
    spectrum ℝ (P (resolventSymbol 1)) ⊆ Set.Icc 0 1 := by
  intro x hx
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mpr (resolventPositive hP))
  have hnonneg := spectrum_nonneg_of_nonneg hpos hx
  refine ⟨hnonneg, ?_⟩
  have hsymbol : IsSymbol (resolventSymbol 1) := by
    rw [resolventSymbol_eq]
    exact pullbackSymbol continuous_id.continuousOn
  have hnorm := hP.norm_le (resolventSymbol 1) hsymbol 1 zero_le_one fun r => by
    rw [resolventSymbol_eq]
    simpa [abs_of_nonneg (resolventPoint r).property.1] using (resolventPoint r).property.2
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using
    (spectrum.norm_le_norm_of_mem hx).trans hnorm

private theorem pullbackPower (n : ℕ) :
    P (fun r => ((resolventPoint r : ℝ) : ℂ) ^ n) = P (resolventSymbol 1) ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using hP.one
  | succ n ih =>
    rw [pow_succ, show (fun r => ((resolventPoint r : ℝ) : ℂ) ^ (n + 1)) =
      (fun r => ((resolventPoint r : ℝ) : ℂ) ^ n * ((resolventPoint r : ℝ) : ℂ)) by
        simp only [pow_succ]]
    have hn : IsSymbol (fun r => ((resolventPoint r : ℝ) : ℂ) ^ n) := by
      simpa only [Complex.ofReal_pow] using
        (pullbackSymbol (h := fun x => x ^ n) (continuous_id.pow n).continuousOn)
    have hR : IsSymbol (fun r => ((resolventPoint r : ℝ) : ℂ)) :=
      pullbackSymbol continuous_id.continuousOn
    rw [hP.mul _ _ hn hR, ih, ← resolventSymbol_eq]

private theorem pullbackPolynomial (q : Polynomial ℝ) :
    P (fun r => Complex.ofReal (q.eval (resolventPoint r : ℝ))) =
      Polynomial.aeval (P (resolventSymbol 1)) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Complex.ofReal_add, map_add]
    rw [hP.add _ _ (pullbackSymbol p.continuous.continuousOn)
      (pullbackSymbol q.continuous.continuousOn), hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
    have hn : IsSymbol (fun r => ((resolventPoint r : ℝ) : ℂ) ^ n) := by
      simpa only [Complex.ofReal_pow] using
        (pullbackSymbol (h := fun x => x ^ n) (continuous_id.pow n).continuousOn)
    rw [hP.smul _ _ hn, pullbackPower hP, Polynomial.aeval_monomial, Algebra.smul_def]
    rfl

private theorem pullback_eq_cfc (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1)) :
    P (fun r => Complex.ofReal (h (resolventPoint r))) = cfc h (P (resolventSymbol 1)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  let R := P (resolventSymbol 1)
  have hR : IsSelfAdjoint R := (resolventPositive hP).isSelfAdjoint
  have hhR := hh.mono (resolventSpectrum hP)
  have hpoly : ∀ j : ℕ, ∃ p : Polynomial ℝ,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - h x| < 1 / (j + 1) :=
    fun j => exists_polynomial_near_of_continuousOn 0 1 h hh _ (by positivity)
  choose p hp using hpoly
  have hbound (j : ℕ) : (1 : ℝ) / (j + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have pointwise (r : ℝ≥0) :
      Tendsto (fun j => (p j).eval (resolventPoint r : ℝ)) atTop (𝓝 (h (resolventPoint r))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => (hp j _ (resolventPoint r).property).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hfun (f : E) := hP.strong_limit _ _ (C + 1)
    (fun j => pullbackSymbol (p j).continuous.continuousOn) (pullbackSymbol hh)
    (fun j r => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h₁ := abs_sub_abs_le_abs_sub ((p j).eval (resolventPoint r : ℝ)) (h (resolventPoint r))
      have h₂ := hp j _ (resolventPoint r).property
      have h₃ := hC _ (resolventPoint r).property
      rw [Real.norm_eq_abs] at h₃
      linarith [hbound j])
    (fun r => (Complex.continuous_ofReal.tendsto _).comp (pointwise r)) f
  have hop : Tendsto (fun j => cfc (fun x => (p j).eval x) R) atTop (𝓝 (cfc h R)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [dist_eq_norm, ← cfc_sub _ _ _ (p j).continuous.continuousOn hhR]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    simpa [Real.norm_eq_abs] using (hp j x (resolventSpectrum hP hx)).le
  ext f
  refine tendsto_nhds_unique (hfun f) ?_
  have happly :=
    ((ContinuousLinearMap.apply ℂ E f).continuous.tendsto (cfc h R)).comp hop
  change Tendsto (fun j => cfc (fun x => (p j).eval x) R f) atTop (𝓝 (cfc h R f)) at happly
  simpa only [pullbackPolynomial hP, cfc_polynomial _ _ hR] using happly

end

universe u v

private theorem spectrumCfc : SpectrumCfc.Stmt.{u, v} := by
  intro E _ _ _ F _ _ _ G P hP h hh
  exact pullback_eq_cfc hP.calculus h hh

theorem SpectrumCfc.proof : SpectrumCfc.Stmt := spectrumCfc

end SigmaModel.Bg
