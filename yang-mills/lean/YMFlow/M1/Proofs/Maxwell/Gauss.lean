module

public import YMFlow.M1.Proofs.Maxwell.Ibp
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian07
import YMFlow.Lib.Gaussian.XU1
public import YMFlow.Lib.Misc.Misc11

/-!
# The model integral (Statement 4.18, Step 2, note:998-1002)

`I(k) = (k₀²+k₁²)|k|^{-2} e^{-|k|²}` satisfies
`|∫_{ℝ⁴} I(k) e^{-iRk₃} dk - 16π²/R⁴| ≤ 128π²/R⁶`: `|k|^{-2}e^{-|k|²} = ∫_{t>1} e^{-t|k|²} dt`, Fubini,
the product of four one-dimensional integrals (`Facts.Gauss.ModelIntegralStmt`, `integral_gaussian`)
gives `π² t^{-3} e^{-R²/4t}`, and `∫_{t>1} t^{-3} e^{-c/t} dt = (1 - e^{-c}(1+c))/c²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M1.Maxwell

open YMFlow

/-- The integrand of the `t`-representation. -/
def gt (R : ℝ) (k : Dir → ℝ) (t : ℝ) : ℂ :=
  (((k 0 ^ 2 + k 1 ^ 2) * Real.exp (-t * Lib.Misc.sqn k) : ℝ) : ℂ) * Lib.Gaussian.wave (-R) (k 3)

private lemma integral_gt (R : ℝ) (k : Dir → ℝ) :
    ∫ t in Ioi (1 : ℝ), gt R k t = (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave (-R) (k 3) := by
  unfold gt
  rw [integral_mul_const, integral_complex_ofReal]
  congr 2
  rcases (Lib.Misc.sqn_nonneg k).lt_or_eq with h | h
  · rw [integral_const_mul, Lib.Gaussian.integral_t _ h]
    unfold Lib.Gaussian.Imod
    ring
  · have h0 : k 0 ^ 2 + k 1 ^ 2 = 0 :=
      le_antisymm (h ▸ Lib.Gaussian.num_le_qr k) (by positivity)
    simp [Lib.Gaussian.Imod, h0]

private lemma norm_gt (R : ℝ) (k : Dir → ℝ) (t : ℝ) :
    ‖gt R k t‖ = (k 0 ^ 2 + k 1 ^ 2) * Real.exp (-t * Lib.Misc.sqn k) := by
  unfold gt
  rw [norm_mul, Lib.Gaussian.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

private lemma integrable_gt (R : ℝ) :
    Integrable (Function.uncurry (gt R)) (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
  have hc : Continuous (Function.uncurry (gt R)) := by
    unfold Function.uncurry gt
    have := Lib.Gaussian.continuous_qr
    have := Lib.Gaussian.continuous_wave (-R)
    fun_prop
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun k => ?_
    rcases (Lib.Misc.sqn_nonneg k).lt_or_eq with h | h
    · refine Integrable.mono' ((Lib.Gaussian.integrableOn_t _ h).const_mul (k 0 ^ 2 + k 1 ^ 2))
        (hc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      simp only [Function.uncurry_apply_pair]
      rw [norm_gt]
    · have h0 : k 0 ^ 2 + k 1 ^ 2 = 0 :=
        le_antisymm (h ▸ Lib.Gaussian.num_le_qr k) (by positivity)
      have : (fun t => Function.uncurry (gt R) (k, t)) = fun _ => 0 := by
        funext t; simp [gt, h0]
      rw [this]
      exact integrable_zero _ _ _
  · have he : (fun k : Dir → ℝ => ∫ t, ‖Function.uncurry (gt R) (k, t)‖ ∂volume.restrict (Ioi 1)) =
        Lib.Gaussian.Imod := by
      funext k
      simp only [Function.uncurry_apply_pair, norm_gt]
      rcases (Lib.Misc.sqn_nonneg k).lt_or_eq with h | h
      · rw [integral_const_mul, Lib.Gaussian.integral_t _ h]
        unfold Lib.Gaussian.Imod
        ring
      · have h0 : k 0 ^ 2 + k 1 ^ 2 = 0 :=
          le_antisymm (h ▸ Lib.Gaussian.num_le_qr k) (by positivity)
        simp [Lib.Gaussian.Imod, h0]
    rw [he]
    exact Lib.Gaussian.integrable_Imod

/-- Fubini in `(k, t)`. -/
theorem integral_Imod_eq (R : ℝ) :
    ∫ k, (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave (-R) (k 3) = ∫ t in Ioi (1 : ℝ), ∫ k, gt R k t := by
  simp_rw [← integral_gt]
  exact integral_integral_swap (integrable_gt R)

/-! ## The product of four one-dimensional integrals -/

private def gA (t s : ℝ) : ℂ := ((s ^ 2 * Real.exp (-t * s ^ 2) : ℝ) : ℂ)

private def gB (t s : ℝ) : ℂ := ((Real.exp (-t * s ^ 2) : ℝ) : ℂ)

private def gW (t R s : ℝ) : ℂ := ((Real.exp (-t * s ^ 2) : ℝ) : ℂ) * Lib.Gaussian.wave (-R) s

private def F0 (t R : ℝ) (α : Dir) : ℝ → ℂ :=
  if α = 0 then gA t else if α = 3 then gW t R else gB t

private def F1 (t R : ℝ) (α : Dir) : ℝ → ℂ :=
  if α = 1 then gA t else if α = 3 then gW t R else gB t

private lemma gt_eq_prod (R t : ℝ) (k : Dir → ℝ) :
    gt R k t = ∏ α, F0 t R α (k α) + ∏ α, F1 t R α (k α) := by
  simp only [gt, F0, F1, Fin.prod_univ_four, Lib.Gaussian.exp_neg_qr]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, gA, gB, gW]
  push_cast
  ring

private lemma integrable_gA (t : ℝ) (ht : 0 < t) : Integrable (gA t) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ht (s := 2) (by norm_num)
  simp_rw [Real.rpow_two] at h
  exact h.ofReal

private lemma integrable_gB (t : ℝ) (ht : 0 < t) : Integrable (gB t) :=
  (integrable_exp_neg_mul_sq ht).ofReal

private lemma integrable_gW (t R : ℝ) (ht : 0 < t) : Integrable (gW t R) := by
  refine (integrable_gB t ht).mul_bdd (c := 1) (Lib.Gaussian.continuous_wave _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (Lib.Gaussian.norm_wave _ x).le

private lemma integral_gA (hM : Facts.Gauss.ModelIntegralStmt) (t : ℝ) (ht : 0 < t) :
    ∫ s, gA t s = ((Real.sqrt Real.pi / (2 * t ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
  unfold gA
  rw [integral_complex_ofReal, hM.2 t ht]

private lemma integral_gB (t : ℝ) : ∫ s, gB t s = ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by
  unfold gB
  rw [integral_complex_ofReal, integral_gaussian]

private lemma integral_gW (hM : Facts.Gauss.ModelIntegralStmt) (t R : ℝ) (ht : 0 < t) :
    ∫ s, gW t R s = ((Real.sqrt (Real.pi / t) * Real.exp (-(R ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  have h := hM.1 t (-R) ht
  have he : ∀ s : ℝ, gW t R s =
      Complex.exp (-(t : ℂ) * (s : ℂ) ^ 2 + Complex.I * ((-R : ℝ) : ℂ) * s) := by
    intro s
    unfold gW Lib.Gaussian.wave
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [h]
  push_cast
  ring_nf

private lemma rpow_three_halves {t : ℝ} (ht : 0 < t) : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma prod_value {t : ℝ} (ht : 0 < t) (E : ℝ) :
    Real.sqrt Real.pi / (2 * t ^ (3 / 2 : ℝ)) * Real.sqrt (Real.pi / t) *
      Real.sqrt (Real.pi / t) * (Real.sqrt (Real.pi / t) * E) = Real.pi ^ 2 / (2 * t ^ 3) * E := by
  rw [rpow_three_halves ht, Real.sqrt_div' _ ht.le]
  have h1 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h3 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  field_simp
  rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
    show Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 by ring, h1, h2]
  ring

/-- `∫_{ℝ⁴} (k₀²+k₁²) e^{-t|k|²} e^{-iRk₃} dk = π² t^{-3} e^{-R²/4t}`. -/
theorem integral_gt_k (hM : Facts.Gauss.ModelIntegralStmt) (R t : ℝ) (ht : 0 < t) :
    ∫ k, gt R k t = ((Real.pi ^ 2 / t ^ 3 * Real.exp (-(R ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  have hF0 : ∀ α, Integrable (F0 t R α) := by
    intro α
    fin_cases α <;> simp only [F0, Fin.isValue, Fin.reduceEq, if_true, if_false, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
    · exact integrable_gA t ht
    · exact integrable_gB t ht
    · exact integrable_gB t ht
    · exact integrable_gW t R ht
  have hF1 : ∀ α, Integrable (F1 t R α) := by
    intro α
    fin_cases α <;> simp only [F1, Fin.isValue, Fin.reduceEq, if_true, if_false, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
    · exact integrable_gB t ht
    · exact integrable_gA t ht
    · exact integrable_gB t ht
    · exact integrable_gW t R ht
  simp_rw [gt_eq_prod]
  rw [integral_add (Lib.Gaussian.integrable_F _ hF0) (Lib.Gaussian.integrable_F _ hF1),
    integral_fintype_prod_volume_eq_prod, integral_fintype_prod_volume_eq_prod]
  simp only [Fin.prod_univ_four, F0, F1, Fin.isValue, Fin.reduceEq, if_true, if_false]
  rw [integral_gA hM t ht, integral_gB, integral_gW hM t R ht]
  have h := prod_value ht (Real.exp (-(R ^ 2 / (4 * t))))
  apply_fun (fun x : ℝ => (x : ℂ)) at h
  push_cast at h ⊢
  linear_combination 2 * h

/-! ## The integral over `t` -/

/-- **The model integral**: `|∫ I(k) e^{-iRk₃} dk - 16π²/R⁴| ≤ 128π²/R⁶`. -/
theorem gauss_model (hM : Facts.Gauss.ModelIntegralStmt) (R : ℝ) (hR : R ≠ 0) :
    ‖(∫ k, (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave (-R) (k 3)) - ((16 * Real.pi ^ 2 / R ^ 4 : ℝ) : ℂ)‖ ≤
      128 * Real.pi ^ 2 / R ^ 6 := by
  set c := R ^ 2 / 4 with hcdef
  have hc : 0 < c := by positivity
  have h1 : ∫ t in Ioi (1 : ℝ), ∫ k, gt R k t =
      ∫ t in Ioi (1 : ℝ), (((Real.pi ^ 2 * (Real.exp (-(c / t)) / t ^ 3)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [integral_gt_k hM R t ht0]
    congr 1
    rw [hcdef, show R ^ 2 / (4 * t) = R ^ 2 / 4 / t by field_simp]
    ring
  rw [integral_Imod_eq, h1, integral_complex_ofReal, integral_const_mul,
    Lib.Gaussian.integral_exp_div_cube c hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hR4 : 16 * Real.pi ^ 2 / R ^ 4 = Real.pi ^ 2 / c ^ 2 := by
    rw [hcdef]; field_simp; ring
  rw [hR4, show Real.pi ^ 2 * ((1 - Real.exp (-c) * (1 + c)) / c ^ 2) - Real.pi ^ 2 / c ^ 2 =
    -(Real.pi ^ 2 / c ^ 2 * (Real.exp (-c) * (1 + c))) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  calc Real.pi ^ 2 / c ^ 2 * (Real.exp (-c) * (1 + c)) ≤ Real.pi ^ 2 / c ^ 2 * (2 / c) := by
        gcongr; exact Lib.Gaussian.exp_bound c hc
    _ = 128 * Real.pi ^ 2 / R ^ 6 := by rw [hcdef]; field_simp; ring

end YMFlow.M1.Maxwell
