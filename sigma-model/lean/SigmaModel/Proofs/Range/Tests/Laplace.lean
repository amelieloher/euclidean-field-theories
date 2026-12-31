module

public import SigmaModel.Statements.Bg.Oper.Spectrum
import SigmaModel.Proofs.Bg.Oper.Uniqueness.Average
import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Laplace transform of a form-calculus heat orbit
P2:L6353, L6473 and P1:L6277–6281.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace SigmaModel.Bg.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Laplace integral at a positive shift is the rescaled resolvent multiplier. -/
theorem laplace_heat_resolvent (P : (ℝ≥0 → ℂ) → E →L[ℂ] E)
    (hP : IsCalculus P) (v : ℝ) (hv : 0 < v) (f g : E) :
    IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) * ⟪g, heat P t f⟫_ℂ) (Ioi 0) ∧
      (v : ℂ) * (∫ t in Ioi (0 : ℝ),
        (Real.exp (-v * t) : ℂ) * ⟪g, heat P t f⟫_ℂ) =
          ⟪g, P (resolventSymbol v⁻¹) f⟫_ℂ := by
  let ρ := volume.restrict (Ioi (0 : ℝ))
  let m : ℝ → ℝ≥0 → ℂ := fun t r => (Real.exp (-v * t) : ℂ) * heatSymbol t r
  have hm : Measurable (Function.uncurry m) := by
    unfold m heatSymbol Function.uncurry
    fun_prop
  have hB : Integrable (fun t : ℝ => Real.exp (-v * t)) ρ :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hv) 0
  have hbound (t : ℝ) (r : ℝ≥0) : ‖m t r‖ ≤ Real.exp (-v * t) := by
    rw [show m t r = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    unfold heatSymbol
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (le_max_right _ _)) r.2))
  obtain ⟨_, hAverage⟩ := SpectrumAverage.proof E P hP ℝ ρ m _ hm hB hbound
  obtain ⟨hInt, hEq⟩ := hAverage f
  have hscalar (r : ℝ≥0) : (∫ t, m t r ∂ρ) =
      (v : ℂ)⁻¹ * resolventSymbol v⁻¹ r := by
    have h : (∫ t, m t r ∂ρ) =
        ∫ t, (Real.exp (-(v + (r : ℝ)) * t) : ℂ) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      simp only [m, heatSymbol, max_eq_left (le_of_lt ht), ← Complex.ofReal_mul,
        ← Real.exp_add]
      congr 2
      ring
    refine h.trans ((integral_ofReal (𝕜 := ℂ) (μ := ρ)
      (f := fun t => Real.exp (-(v + (r : ℝ)) * t))).trans ?_)
    dsimp only [ρ]
    have hpos : 0 < v + (r : ℝ) := add_pos_of_pos_of_nonneg hv r.2
    have he := integral_exp_mul_Ioi (c := (0 : ℝ)) (neg_neg_of_pos hpos)
    rw [he]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
    unfold resolventSymbol
    push_cast
    have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hr' : (v : ℂ) + (r : ℂ) ≠ 0 := by
      exact_mod_cast (show v + (r : ℝ) ≠ 0 by positivity)
    field_simp [hr']
    rfl
  have hR : IsSymbol (resolventSymbol v⁻¹) :=
    HeatCalculus.resolvent_isSymbol (inv_nonneg.mpr hv.le)
  have hpoint (t : ℝ) : P (m t) f = (Real.exp (-v * t) : ℂ) • heat P t f := by
    have hs : IsSymbol (heatSymbol t) := by
      refine ⟨by unfold heatSymbol; fun_prop, 1, fun r => ?_⟩
      unfold heatSymbol
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (le_max_right _ _)) r.2)
    change P (fun r => (Real.exp (-v * t) : ℂ) * heatSymbol t r) f = _
    rw [hP.smul _ _ hs]
    rfl
  have hint : Integrable (fun t => ⟪g, P (m t) f⟫_ℂ) ρ :=
    (innerSL ℂ g).integrable_comp hInt
  simp_rw [hpoint, inner_smul_right] at hint
  refine ⟨hint, ?_⟩
  have he := congrArg (innerSL ℂ g) hEq
  rw [← (innerSL ℂ g).integral_comp_comm hInt] at he
  change ⟪g, P (fun r => ∫ t, m t r ∂ρ) f⟫_ℂ =
    ∫ t, ⟪g, P (m t) f⟫_ℂ ∂ρ at he
  simp_rw [hscalar, hP.smul _ _ hR, smul_apply] at he
  simp_rw [hpoint, inner_smul_right] at he
  rw [← he, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hv.ne'), one_mul]

end SigmaModel.Bg.Spectrum
