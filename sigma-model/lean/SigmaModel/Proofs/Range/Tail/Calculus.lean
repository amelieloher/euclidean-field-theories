module

public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives
public import SigmaModel.Statements.Range.Spectral

/-!
# Cutoff calculus for RelaxHeatPairingTail and RelaxHeatInverse
P2:L6445–6450, L6576–6593.
-/

public section

open scoped NNReal InnerProductSpace
namespace SigmaModel.RangeTail
open Bg.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

theorem symbol_mul {m n : ℝ≥0 → ℂ} (hm : IsSymbol m) (hn : IsSymbol n) :
    IsSymbol (fun r => m r * n r) := by
  obtain ⟨M, hM⟩ := hm.2
  obtain ⟨N, hN⟩ := hn.2
  refine ⟨hm.1.mul hn.1, M * N, fun r => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM r) (hN r) (norm_nonneg _) ((norm_nonneg _).trans (hM r))

theorem cutoff_symbol (g : ℝ) : IsSymbol (fun r => if (r : ℝ) < g then 1 else 0) := by
  refine ⟨measurable_const.ite (measurableSet_lt NNReal.continuous_coe.measurable
    measurable_const) measurable_const, 1, ?_⟩
  intro r
  by_cases hr : (r : ℝ) < g <;> simp [hr]

theorem cutoff_apply (hP : IsCalculus P) {g : ℝ} {f : E}
    (hf : P (fun r => if (r : ℝ) < g then 1 else 0) f = 0)
    {m : ℝ≥0 → ℂ} (hm : IsSymbol m) :
    P (fun r => if g ≤ (r : ℝ) then m r else 0) f = P m f := by
  let b : ℝ≥0 → ℂ := fun r => if (r : ℝ) < g then 1 else 0
  have hcut : IsSymbol (fun r => if g ≤ (r : ℝ) then m r else 0) := by
    obtain ⟨M, hM⟩ := hm.2
    refine ⟨hm.1.ite (measurableSet_le measurable_const
      NNReal.continuous_coe.measurable) measurable_const, M, ?_⟩
    intro r
    by_cases hr : g ≤ (r : ℝ)
    · simpa [hr] using hM r
    · simpa [hr] using (norm_nonneg (m r)).trans (hM r)
  have he : (fun r : ℝ≥0 => (if g ≤ (r : ℝ) then m r else 0) + m r * b r) = m := by
    funext r
    by_cases hr : g ≤ (r : ℝ)
    · simp [b, hr, not_lt.mpr hr]
    · simp [b, hr, lt_of_not_ge hr]
  have ha := hP.add _ _ hcut (symbol_mul hm (cutoff_symbol g))
  rw [he, hP.mul _ _ hm (cutoff_symbol g)] at ha
  have hh := DFunLike.congr_fun ha f
  change P m f = _ + P m (P b f) at hh
  rw [show P b f = 0 from hf, map_zero, add_zero] at hh
  exact hh.symm

theorem heat_symbol (t : ℝ) : IsSymbol (Bg.Spectrum.heatSymbol t) := by
  refine ⟨(Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))).measurable,
    1, fun r => ?_⟩
  rw [Bg.Spectrum.heatSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) r.coe_nonneg)

theorem generator_symbol {t : ℝ} (ht : 0 < t) :
    IsSymbol (fun r => (r : ℂ) * Bg.Spectrum.heatSymbol t r) := by
  refine ⟨(Complex.continuous_ofReal.comp continuous_subtype_val).measurable.mul
    (heat_symbol t).1, t⁻¹, fun r => ?_⟩
  change ‖(r : ℂ) * Bg.Spectrum.heatSymbol t r‖ ≤ t⁻¹
  rw [Bg.Spectrum.heatSymbol, max_eq_left ht.le, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg r.coe_nonneg, abs_of_pos (Real.exp_pos _),
    ← one_div, le_div_iff₀ ht, neg_mul, Real.exp_neg]
  calc
    _ = (t * (r : ℝ)) / Real.exp (t * r) := by ring
    _ ≤ 1 := (div_le_one (Real.exp_pos _)).2
      (by linarith [Real.add_one_le_exp (t * r)])

theorem cutoff_weighted_heat_norm (hP : IsCalculus P) {g v : ℝ} {f : E}
    (hf : P (fun r => if (r : ℝ) < g then 1 else 0) f = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(Real.exp (-v * t) : ℂ) • Bg.Spectrum.heat P t f‖ ≤ Real.exp (-(g + v) * t) * ‖f‖ := by
  let m : ℝ≥0 → ℂ := fun r =>
    if g ≤ (r : ℝ) then (Real.exp (-v * t) : ℂ) * Bg.Spectrum.heatSymbol t r else 0
  have hm : IsSymbol (fun r => (Real.exp (-v * t) : ℂ) * Bg.Spectrum.heatSymbol t r) :=
    symbol_mul ⟨measurable_const, _, fun _ => le_rfl⟩ (heat_symbol t)
  have hbound (r : ℝ≥0) : ‖m r‖ ≤ Real.exp (-(g + v) * t) := by
    dsimp [m]
    split
    · rename_i hr
      rw [Bg.Spectrum.heatSymbol, max_eq_left ht, ← Complex.ofReal_mul, ← Real.exp_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) ht]
    · simpa using (Real.exp_pos (-(g + v) * t)).le
  have hs : IsSymbol m := ⟨hm.1.ite
    (measurableSet_le measurable_const NNReal.continuous_coe.measurable)
    measurable_const, _, hbound⟩
  have he := cutoff_apply hP hf hm
  rw [hP.smul _ _ (heat_symbol t)] at he
  change P m f = (Real.exp (-v * t) : ℂ) • Bg.Spectrum.heat P t f at he
  rw [← he]
  exact ((P m).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (hP.norm_le m hs _ (Real.exp_pos _).le hbound) (norm_nonneg _))

end SigmaModel.RangeTail



