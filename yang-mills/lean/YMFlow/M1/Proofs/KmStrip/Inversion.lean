module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.GaussStep
import YMFlow.Lib.SUChart.SUChart01

/-!
# KmStrip: summable rows and the Fourier inversion of a translation invariant kernel

For a kernel `Y` of the class (e.class) the rows are summable (finite `wnorm`), the symbol
`Ŷ` is continuous, and by Fact 2.1 `Y(e,e') = (2π)^{-4} ∫ Ŷ(k)_{ii'} e^{ik·(x-x')} dk`
(`covKernel_eq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.KmStrip

open YMFlow MeasureTheory
open scoped ENNReal NNReal

theorem summable_row {η ν : ℝ} {K : Kern} (hν : 0 < ν) (h : InClass η ν K) (e : Link ℤ) :
    Summable fun f => |K e f| := by
  have h1 : (∑' f : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e f)) * (‖K e f‖₊ : ℝ≥0∞)) ≤
      ENNReal.ofReal η⁻¹ :=
    le_trans (le_max_left _ _) (le_trans (le_iSup (fun e : Link ℤ => max
      (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
      (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))) e)
      h.wnorm_le)
  have h2 : (∑' f : Link ℤ, (‖K e f‖₊ : ℝ≥0∞)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (ENNReal.tsum_le_tsum fun f => ?_) h1)
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ν * ldist e f)) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      positivity
    calc (‖K e f‖₊ : ℝ≥0∞) = 1 * (‖K e f‖₊ : ℝ≥0∞) := (one_mul _).symm
      _ ≤ _ := by gcongr
  have h3 := ENNReal.tsum_coe_ne_top_iff_summable.1 h2
  have h4 := NNReal.summable_coe.2 h3
  simpa [Real.norm_eq_abs] using h4

theorem summable_col {Y : Kern} {e : Link ℤ} (hrow : Summable fun f => |Y e f|) (j : Dir) :
    Summable fun z : Pt ℤ => |Y e (z, j)| :=
  hrow.comp_injective fun _ _ h => (Prod.mk.inj h).1

theorem ewave_sub' (k : Dir → ℝ) (x y : Pt ℤ) : ewave k (x - y) = ewave k x * star (ewave k y) := by
  rw [Lib.SUChart.star_ewave, sub_eq_add_neg, ewave_add]

theorem continuous_symbolK {Y : Kern} (hrow : ∀ i, Summable fun f => |Y (0, i) f|) (i j : Dir) :
    Continuous fun k => Y.symbolK k i j := by
  unfold Kern.symbolK
  simp only [Matrix.of_apply]
  refine continuous_tsum (u := fun z => |Y (0, i) (z, j)|) (fun z => ?_) (summable_col (hrow i) j)
    (fun z k => ?_)
  · fun_prop
  · simp only [exp_I_sum_eq_ewave, norm_mul, norm_ewave, Complex.norm_real, mul_one,
      Real.norm_eq_abs, le_refl]

theorem symbolK_eq_tsum_neg (Y : Kern) (k : Dir → ℝ) (i j : Dir) :
    Y.symbolK k i j = ∑' x : Pt ℤ, (Y (0, i) (-x, j) : ℂ) * star (ewave k x) := by
  have h1 : ∀ x : Pt ℤ, (Y (0, i) (-x, j) : ℂ) * star (ewave k x) =
      (fun z : Pt ℤ => (Y (0, i) (z, j) : ℂ) * ewave k z) (-x) := fun x => by
    simp only [Lib.SUChart.star_ewave]
  simp only [h1]
  have h2 := (Equiv.neg (Pt ℤ)).tsum_eq (fun z : Pt ℤ => (Y (0, i) (z, j) : ℂ) * ewave k z)
  refine Eq.trans ?_ h2.symm
  simp only [Kern.symbolK, Matrix.of_apply, exp_I_sum_eq_ewave]

/-- The Fourier inversion of a translation invariant kernel with summable rows (Fact 2.1). -/
theorem inversion (hF : Facts.Fourier.Stmt) {Y : Kern} (hT : Y.TransInv)
    (hrow : ∀ i, Summable fun f => |Y (0, i) f|) (e e' : Link ℤ) :
    ((Y e e' : ℝ) : ℂ) = ∫ k, Y.symbolK k e.2 e'.2 * ewave k (e.1 - e'.1) ∂fourierMeasure := by
  obtain ⟨FT, -, -, hinv, -, hl1, -⟩ := hF
  set i := e.2
  set j := e'.2
  have hs : Summable fun x : Pt ℤ => ‖((Y (0, i) (-x, j) : ℝ) : ℂ)‖ := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (Equiv.neg (Pt ℤ)).summable_iff.2 (summable_col (hrow i) j)
  have hmem : Memℓp (fun x : Pt ℤ => ((Y (0, i) (-x, j) : ℝ) : ℂ)) 2 := by
    refine Memℓp.of_exponent_ge (p := 2) (q := 1) ?_ (by norm_num)
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hs
  set a : FourierSeq := ⟨_, hmem⟩ with ha
  have ha' : ∀ x, a x = ((Y (0, i) (-x, j) : ℝ) : ℂ) := fun x => rfl
  obtain ⟨-, -, hae⟩ := hl1 a (by simpa [ha'] using hs)
  have hY : Y e e' = Y (0, i) (-(e.1 - e'.1), j) := by
    have := hT (-e.1) e e'
    simp only [add_neg_cancel] at this
    rw [← this]
    congr 2
    funext a
    simp [sub_eq_add_neg]
  rw [hY, ← ha', (hinv a (e.1 - e'.1)).2]
  refine integral_congr_ae ?_
  filter_upwards [hae] with k hk
  rw [hk, symbolK_eq_tsum_neg]

theorem covKernel_eq (hF : Facts.Fourier.Stmt) {Y : Kern} (hT : Y.TransInv)
    (hrow : ∀ i, Summable fun f => |Y (0, i) f|) (e e' : Link ℤ) :
    Y e e' = covKernel Y.symbolK e e' := by
  have h := congrArg Complex.re (inversion hF hT hrow e e')
  unfold fourierMeasure at h
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  simp only [Complex.ofReal_re, Complex.smul_re, smul_eq_mul] at h
  rw [h]
  unfold covKernel
  congr 2
  refine integral_congr_ae ?_
  filter_upwards with k
  rw [ewave_sub']
  ring

end YMFlow.M1.KmStrip
