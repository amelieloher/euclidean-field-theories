module

public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.SUChart.PJ1
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor13

/-!
# The logarithm near the identity

`‖skewPart M‖ ≤ ‖M‖ / √N` (the projection to the Lie algebra is orthogonal for the Frobenius
product), hence `‖log V‖ ≤ 2 |V|` for `|V|` small: the hypothesis `hlog` of the library Laplace
coordinates.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open scoped Matrix.Norms.Frobenius Matrix
open YMFlow
variable {N : ℕ}

/-- The projection property: `Re tr(Sᴴ M) = Re tr(Sᴴ S)` for `S` the Lie part of `M`. -/
theorem re_trace_skewPart (M : Matrix (Fin N) (Fin N) ℂ) :
    (((skewPart M).matᴴ * M).trace).re = (((skewPart M).matᴴ * (skewPart M).mat).trace).re := by
  set Y := (skewPart M).mat with hY
  have hYs : Yᴴ = -Y := YMFlow.Lib.SUChart.lie_star (skewPart M)
  have hYt : Y.trace = 0 := YMFlow.Lib.SUChart.lie_trace (skewPart M)
  have hYdef : Y = (2⁻¹ : ℂ) • (M - Mᴴ) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (M - Mᴴ).trace)) • 1 := rfl
  have hc : ((Y * Mᴴ).trace).re = -((Y * M).trace).re := by
    have : (Y * Mᴴ).trace = -star ((Y * M).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hYs, Matrix.mul_neg,
        Matrix.trace_neg, Matrix.trace_mul_comm, neg_neg]
    rw [this]
    simp
  have hYY : (Y * Y).trace = (2⁻¹ : ℂ) * ((Y * M).trace - (Y * Mᴴ).trace) := by
    have e : (Y * Y).trace = (Y * ((2⁻¹ : ℂ) • (M - Mᴴ) -
        ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (M - Mᴴ).trace)) • 1)).trace := by rw [← hYdef]
    rw [e, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, hYt, smul_zero, sub_zero, Matrix.mul_sub,
      Matrix.trace_sub, smul_eq_mul]
  rw [hYs, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg, hYY]
  simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  rw [hc]
  norm_num
  ring

/-- `‖skewPart M‖² N + ‖S - M‖² = ‖M‖²` (Pythagoras), hence the bound. -/
theorem norm_skewPart_le (M : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt N * ‖skewPart M‖ ≤ ‖M‖ := by
  rw [← YMFlow.Lib.SUChart.frob_lie]
  set Y := (skewPart M).mat
  have h := re_trace_skewPart M
  have e1 := YMFlow.Lib.Misc.frob_sq (Y - M)
  have e2 := YMFlow.Lib.Misc.frob_sq Y
  have e3 := YMFlow.Lib.Misc.frob_sq M
  have hc : ((Mᴴ * Y).trace).re = ((Yᴴ * M).trace).re := by
    have : (Mᴴ * Y).trace = star ((Yᴴ * M).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [this]
    simp
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, hc, h] at e1
  have hpos : 0 ≤ ‖Y - M‖ ^ 2 := sq_nonneg _
  have : ‖Y‖ ^ 2 ≤ ‖M‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- `‖log V‖ ≤ 2 |V|` for `|V|` small, with `exp (log V) = V`. -/
theorem exists_log_small (hN : 0 < N) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ V : SU N, absSU V ≤ c₀ → expSU (logSU V) = V ∧ ‖logSU V‖ ≤ 2 * absSU V := by
  obtain ⟨η, hη, hexp⟩ := YMFlow.Lib.Taylor.expSU_logSU_of_absSU (N := N) hN
  have hs : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨min η (1 / (2 * Real.sqrt N)), lt_min hη (by positivity), fun V hV => ⟨hexp V
    (hV.trans (min_le_left _ _)), ?_⟩⟩
  have hV2 : absSU V ≤ 1 / (2 * Real.sqrt N) := hV.trans (min_le_right _ _)
  have ha : 0 ≤ absSU V := Real.sqrt_nonneg _
  set D : Matrix (Fin N) (Fin N) ℂ := (V : Matrix (Fin N) (Fin N) ℂ) - 1 with hD
  have hDn : ‖D‖ = Real.sqrt N * absSU V := YMFlow.Lib.Taylor.norm_sub_one_eq hN V
  have hDh : ‖D‖ ≤ 1 / 2 := by
    rw [hDn]
    calc Real.sqrt N * absSU V ≤ Real.sqrt N * (1 / (2 * Real.sqrt N)) := by gcongr
      _ = 1 / 2 := by field_simp
  have hR := YMFlow.Lib.SUChart.norm_logSeries_sub (N := N) (V : Matrix (Fin N) (Fin N) ℂ) hDh
  have hsplit : logSU V = skewPart D +
      skewPart (logSeries (V : Matrix (Fin N) (Fin N) ℂ) - D) := by
    rw [← YMFlow.Lib.SUChart.skewPart_add, add_sub_cancel]
    rfl
  have h1 := norm_skewPart_le D
  have h2 := norm_skewPart_le (logSeries (V : Matrix (Fin N) (Fin N) ℂ) - D)
  have h3 : Real.sqrt N * ‖logSU V‖ ≤ Real.sqrt N * (absSU V + 2 * Real.sqrt N * absSU V ^ 2) := by
    rw [hsplit]
    calc Real.sqrt N * ‖skewPart D + skewPart (logSeries (V : Matrix (Fin N) (Fin N) ℂ) - D)‖
        ≤ Real.sqrt N * ‖skewPart D‖ +
          Real.sqrt N * ‖skewPart (logSeries (V : Matrix (Fin N) (Fin N) ℂ) - D)‖ := by
          rw [← mul_add]; gcongr; exact norm_add_le _ _
      _ ≤ ‖D‖ + 2 * ‖D‖ ^ 2 := add_le_add h1 (h2.trans hR)
      _ = Real.sqrt N * (absSU V + 2 * Real.sqrt N * absSU V ^ 2) := by rw [hDn]; ring
  have h4 := le_of_mul_le_mul_left h3 hs
  have h5 : 2 * Real.sqrt N * absSU V ^ 2 ≤ absSU V := by
    have : 2 * Real.sqrt N * absSU V ≤ 1 := by
      calc 2 * Real.sqrt N * absSU V ≤ 2 * Real.sqrt N * (1 / (2 * Real.sqrt N)) := by gcongr
        _ = 1 := by field_simp
    nlinarith
  linarith

end YMFlow.M3.Proofs.VacuumGraphs
