module

public import YMFlow.M2.Proofs.MaxwellCone.Gauss1
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import YMFlow.Lib.Gaussian.Gaussian07
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Gaussian.XU1

/-!
# The Gaussian model of l.maxwell (Step 2, 06:519-527)

`𝓘(k) = (k₀²+k₁²)|k|⁻² e^{-|k|²}`. With `|k|⁻²e^{-|k|²} = ∫_{t>1} e^{-t|k|²} dt`, Fubini and the
one-dimensional integrals of `Gauss1`,
`∫_{ℝ⁴} 𝓘(k) e^{-ik·a} dk = ∫_{t>1} π² e^{-c/t} (t⁻³ - d t⁻⁴) dt`, `c = |a|²/4`, `d = (a₀²+a₁²)/4`,
which is at least `π²c⁻²(1 - 2/c - 2d/c)` (`gauss_lower`). Adapted from M1 `Maxwell/Gauss.lean` (there
for `a = Re₄`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M2.Proofs.MaxwellCone

open YMFlow

/-- The wave `e^{-ik·a}`. -/
def ewv (a k : Dir → ℝ) : ℂ := ∏ α, Complex.exp (-(Complex.I * a α * k α))

theorem norm_ewv (a k : Dir → ℝ) : ‖ewv a k‖ = 1 := by
  unfold ewv
  rw [norm_prod]
  refine Finset.prod_eq_one fun α _ => ?_
  rw [Complex.norm_exp]
  simp

theorem continuous_ewv (a : Dir → ℝ) : Continuous (ewv a) := by
  unfold ewv
  fun_prop

theorem star_ewave_eq (k : Dir → ℝ) (x : Pt ℤ) : star (ewave k x) = ewv (fun α => (x α : ℝ)) k := by
  unfold ewave ewv kdot
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_sum]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-! ## The `t`-representation and Fubini -/

/-- The integrand of the `t`-representation. -/
def gt (a k : Dir → ℝ) (t : ℝ) : ℂ :=
  (((k 0 ^ 2 + k 1 ^ 2) * Real.exp (-t * Lib.Misc.sqn k) : ℝ) : ℂ) * ewv a k

private lemma num_zero {k : Dir → ℝ} (h : 0 = Lib.Misc.sqn k) : k 0 ^ 2 + k 1 ^ 2 = 0 :=
  le_antisymm (h ▸ Lib.Gaussian.num_le_qr k) (by positivity)

private lemma integral_gt (a k : Dir → ℝ) :
    ∫ t in Ioi (1 : ℝ), gt a k t = (Lib.Gaussian.Imod k : ℂ) * ewv a k := by
  unfold gt
  rw [integral_mul_const, integral_complex_ofReal]
  congr 2
  rcases (Lib.Misc.sqn_nonneg k).lt_or_eq with h | h
  · rw [integral_const_mul, Lib.Gaussian.integral_t _ h]
    unfold Lib.Gaussian.Imod
    ring
  · simp [Lib.Gaussian.Imod, num_zero h]

private lemma norm_gt (a k : Dir → ℝ) (t : ℝ) :
    ‖gt a k t‖ = (k 0 ^ 2 + k 1 ^ 2) * Real.exp (-t * Lib.Misc.sqn k) := by
  unfold gt
  rw [norm_mul, norm_ewv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

private lemma integrable_gt (a : Dir → ℝ) :
    Integrable (Function.uncurry (gt a)) (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
  have hc : Continuous (Function.uncurry (gt a)) := by
    unfold Function.uncurry gt
    have := Lib.Gaussian.continuous_qr
    have := continuous_ewv a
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
    · have : (fun t => Function.uncurry (gt a) (k, t)) = fun _ => 0 := by
        funext t; simp [gt, num_zero h]
      rw [this]
      exact integrable_zero _ _ _
  · have he : (fun k : Dir → ℝ => ∫ t, ‖Function.uncurry (gt a) (k, t)‖ ∂volume.restrict (Ioi 1)) =
        Lib.Gaussian.Imod := by
      funext k
      simp only [Function.uncurry_apply_pair, norm_gt]
      rcases (Lib.Misc.sqn_nonneg k).lt_or_eq with h | h
      · rw [integral_const_mul, Lib.Gaussian.integral_t _ h]
        unfold Lib.Gaussian.Imod
        ring
      · simp [Lib.Gaussian.Imod, num_zero h]
    rw [he]
    exact Lib.Gaussian.integrable_Imod

private lemma integral_Imod_eq (a : Dir → ℝ) :
    ∫ k, (Lib.Gaussian.Imod k : ℂ) * ewv a k = ∫ t in Ioi (1 : ℝ), ∫ k, gt a k t := by
  simp_rw [← integral_gt]
  exact integral_integral_swap (integrable_gt a)

/-! ## The product of four one-dimensional integrals -/

private def F0 (t : ℝ) (a : Dir → ℝ) (α : Dir) : ℝ → ℂ :=
  if α = 0 then fun s => (s : ℂ) ^ 2 * Ew t (a α) s else Ew t (a α)

private def F1 (t : ℝ) (a : Dir → ℝ) (α : Dir) : ℝ → ℂ :=
  if α = 1 then fun s => (s : ℂ) ^ 2 * Ew t (a α) s else Ew t (a α)

private lemma gt_eq_prod (a : Dir → ℝ) (t : ℝ) (k : Dir → ℝ) :
    gt a k t = ∏ α, F0 t a α (k α) + ∏ α, F1 t a α (k α) := by
  simp only [gt, F0, F1, Fin.prod_univ_four, Lib.Gaussian.exp_neg_qr, ewv, Fin.isValue, Fin.reduceEq, if_true,
    if_false, Ew]
  push_cast
  ring

private lemma prod_value {t : ℝ} (ht : 0 < t) (a : Dir → ℝ) :
    Real.sqrt (Real.pi / t) * Real.exp (-(a 0 ^ 2 / (4 * t))) * (1 / (2 * t) - a 0 ^ 2 / (4 * t ^ 2)) *
      (Real.sqrt (Real.pi / t) * Real.exp (-(a 1 ^ 2 / (4 * t)))) *
      (Real.sqrt (Real.pi / t) * Real.exp (-(a 2 ^ 2 / (4 * t)))) *
      (Real.sqrt (Real.pi / t) * Real.exp (-(a 3 ^ 2 / (4 * t)))) +
    Real.sqrt (Real.pi / t) * Real.exp (-(a 0 ^ 2 / (4 * t))) *
      (Real.sqrt (Real.pi / t) * Real.exp (-(a 1 ^ 2 / (4 * t))) *
        (1 / (2 * t) - a 1 ^ 2 / (4 * t ^ 2))) *
      (Real.sqrt (Real.pi / t) * Real.exp (-(a 2 ^ 2 / (4 * t)))) *
      (Real.sqrt (Real.pi / t) * Real.exp (-(a 3 ^ 2 / (4 * t)))) =
    Real.pi ^ 2 * (Real.exp (-(Lib.Misc.sqn a / 4 / t)) / t ^ 3 -
      (a 0 ^ 2 + a 1 ^ 2) / 4 * (Real.exp (-(Lib.Misc.sqn a / 4 / t)) / t ^ 4)) := by
  have hs : Real.sqrt (Real.pi / t) ^ 2 = Real.pi / t := Real.sq_sqrt (by positivity)
  have he : Real.exp (-(Lib.Misc.sqn a / 4 / t)) = Real.exp (-(a 0 ^ 2 / (4 * t))) *
      Real.exp (-(a 1 ^ 2 / (4 * t))) * Real.exp (-(a 2 ^ 2 / (4 * t))) *
      Real.exp (-(a 3 ^ 2 / (4 * t))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold Lib.Misc.sqn
    rw [Fin.sum_univ_four]
    field_simp
    ring
  rw [he]
  set s := Real.sqrt (Real.pi / t)
  have hs4 : s ^ 4 = (Real.pi / t) ^ 2 := by rw [← hs]; ring
  set e0 := Real.exp (-(a 0 ^ 2 / (4 * t)))
  set e1 := Real.exp (-(a 1 ^ 2 / (4 * t)))
  set e2 := Real.exp (-(a 2 ^ 2 / (4 * t)))
  set e3 := Real.exp (-(a 3 ^ 2 / (4 * t)))
  have hl : s * e0 * (1 / (2 * t) - a 0 ^ 2 / (4 * t ^ 2)) * (s * e1) * (s * e2) * (s * e3) +
      s * e0 * (s * e1 * (1 / (2 * t) - a 1 ^ 2 / (4 * t ^ 2))) * (s * e2) * (s * e3) =
      s ^ 4 * (e0 * e1 * e2 * e3) *
        ((1 / (2 * t) - a 0 ^ 2 / (4 * t ^ 2)) + (1 / (2 * t) - a 1 ^ 2 / (4 * t ^ 2))) := by
    ring
  rw [hl, hs4]
  field_simp
  ring

/-- `∫_{ℝ⁴} (k₀²+k₁²) e^{-t|k|²} e^{-ik·a} dk = π² (e^{-c/t}/t³ - d e^{-c/t}/t⁴)`. -/
private lemma integral_gt_k (a : Dir → ℝ) (t : ℝ) (ht : 0 < t) :
    ∫ k, gt a k t = ((Real.pi ^ 2 * (Real.exp (-(Lib.Misc.sqn a / 4 / t)) / t ^ 3 -
      (a 0 ^ 2 + a 1 ^ 2) / 4 * (Real.exp (-(Lib.Misc.sqn a / 4 / t)) / t ^ 4)) : ℝ) : ℂ) := by
  have hF0 : ∀ α, Integrable (F0 t a α) := by
    intro α
    unfold F0
    split_ifs
    · exact integrable_pow_Ew t _ ht 2
    · exact integrable_Ew t _ ht
  have hF1 : ∀ α, Integrable (F1 t a α) := by
    intro α
    unfold F1
    split_ifs
    · exact integrable_pow_Ew t _ ht 2
    · exact integrable_Ew t _ ht
  simp_rw [gt_eq_prod]
  rw [integral_add (Lib.Gaussian.integrable_F _ hF0) (Lib.Gaussian.integrable_F _ hF1),
    integral_fintype_prod_volume_eq_prod, integral_fintype_prod_volume_eq_prod]
  simp only [Fin.prod_univ_four, F0, F1, Fin.isValue, Fin.reduceEq, if_true, if_false]
  rw [integral_sq_Ew t _ ht, integral_sq_Ew t _ ht, integral_Ew t _ ht, integral_Ew t _ ht,
    integral_Ew t _ ht, integral_Ew t _ ht, ← prod_value ht a]
  push_cast
  ring

/-! ## The integrals over `t` -/

private lemma hasDerivAt_F4 (c t : ℝ) (ht : 0 < t) (hc : c ≠ 0) :
    HasDerivAt (fun t => Real.exp (-(c / t)) * ((c / t) ^ 2 + 2 * (c / t) + 2) / c ^ 3)
      (Real.exp (-(c / t)) / t ^ 4) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun t => c / t) (-(c / t ^ 2)) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul c
    have e : (fun t : ℝ => c / t) = fun t => c * t⁻¹ := by funext t; rw [div_eq_mul_inv]
    rw [e]
    refine h.congr_deriv ?_
    field_simp
  have h2 := (h1.neg.exp.mul (((h1.pow 2).add (h1.const_mul 2)).add_const 2)).div_const (c ^ 3)
  simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one] at h2
  refine h2.congr_deriv ?_
  field_simp
  ring

private lemma integral_exp_div_four (c : ℝ) (hc : 0 < c) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-(c / t)) / t ^ 4 =
      2 / c ^ 3 - Real.exp (-c) * (c ^ 2 + 2 * c + 2) / c ^ 3 := by
  have h0 := Lib.Gaussian.tendsto_cdiv c
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(c / t)) * ((c / t) ^ 2 + 2 * (c / t) + 2) / c ^ 3)
      atTop (𝓝 (Real.exp (-0) * ((0 : ℝ) ^ 2 + 2 * 0 + 2) / c ^ 3)) :=
    (((Real.continuous_exp.tendsto _).comp h0.neg).mul
      (((h0.pow 2).add (h0.const_mul 2)).add_const 2)).div_const _
  have hcont : ContinuousWithinAt
      (fun t : ℝ => Real.exp (-(c / t)) * ((c / t) ^ 2 + 2 * (c / t) + 2) / c ^ 3) (Ici 1) 1 := by
    have : ContinuousAt
        (fun t : ℝ => Real.exp (-(c / t)) * ((c / t) ^ 2 + 2 * (c / t) + 2) / c ^ 3) 1 := by
      fun_prop (disch := norm_num)
    exact this.continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t ht => hasDerivAt_F4 c t (lt_trans one_pos ht) hc.ne')
    (Lib.Gaussian.integrableOn_exp_div_pow c hc 4 (by norm_num)) hlim]
  simp only [neg_zero, Real.exp_zero, div_one]
  ring

/-- **The Gaussian model**: `Re ∫_{ℝ⁴} 𝓘(k) e^{-ik·a} dk ≥ π²c⁻²(1 - 2/c - 2d/c)`,
`c = |a|²/4`, `d = (a₀²+a₁²)/4`. -/
theorem gauss_lower (a : Dir → ℝ) (ha : 0 < Lib.Misc.sqn a) :
    Real.pi ^ 2 / (Lib.Misc.sqn a / 4) ^ 2 *
        (1 - 2 / (Lib.Misc.sqn a / 4) - 2 * ((a 0 ^ 2 + a 1 ^ 2) / 4) / (Lib.Misc.sqn a / 4)) ≤
      (∫ k, (Lib.Gaussian.Imod k : ℂ) * ewv a k).re := by
  set c := Lib.Misc.sqn a / 4 with hcdef
  set d := (a 0 ^ 2 + a 1 ^ 2) / 4 with hddef
  have hc : 0 < c := by positivity
  have hd : 0 ≤ d := by positivity
  have h1 : ∫ t in Ioi (1 : ℝ), ∫ k, gt a k t = ∫ t in Ioi (1 : ℝ),
      (((Real.pi ^ 2 * (Real.exp (-(c / t)) / t ^ 3 - d * (Real.exp (-(c / t)) / t ^ 4))) : ℝ) :
        ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_gt_k a t (lt_trans one_pos ht)
  rw [integral_Imod_eq, h1, integral_complex_ofReal, Complex.ofReal_re, integral_const_mul,
    integral_sub (Lib.Gaussian.integrableOn_exp_div_pow c hc 3 (by norm_num))
      ((Lib.Gaussian.integrableOn_exp_div_pow c hc 4 (by norm_num)).const_mul d),
    integral_const_mul, Lib.Gaussian.integral_exp_div_cube c hc, integral_exp_div_four c hc]
  have hE := Lib.Gaussian.exp_bound c hc
  have hE2 : 0 ≤ Real.exp (-c) * (c ^ 2 + 2 * c + 2) / c ^ 3 := by positivity
  have key : (1 - 2 / c) / c ^ 2 - d * (2 / c ^ 3) ≤
      (1 - Real.exp (-c) * (1 + c)) / c ^ 2 -
        d * (2 / c ^ 3 - Real.exp (-c) * (c ^ 2 + 2 * c + 2) / c ^ 3) := by
    have : (1 - 2 / c) / c ^ 2 ≤ (1 - Real.exp (-c) * (1 + c)) / c ^ 2 := by gcongr
    nlinarith
  calc Real.pi ^ 2 / c ^ 2 * (1 - 2 / c - 2 * d / c) =
        Real.pi ^ 2 * ((1 - 2 / c) / c ^ 2 - d * (2 / c ^ 3)) := by field_simp
    _ ≤ _ := by gcongr

end YMFlow.M2.Proofs.MaxwellCone
