module

public import KPZ.Proofs.Foundations.Flow.SmallStrength.Test
import KPZ.Proofs.Closed.FoundationsFlowBasic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential moment bound along the smoothed flow
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace KPZ.Foundations.SmallStrengthProof

private theorem exp_drift (a : ℝ) (z : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ) :
    ((∑ i, ∑ j, iteratedFDeriv ℝ 2 (Real.exp ∘ signedDifference a) z
      ![Pi.single i 1, Pi.single j 1] * Q i j) -
      ∑ i, fderiv ℝ (Real.exp ∘ signedDifference a) z (Pi.single i 1) * Q i i) / 2 =
    Real.exp (signedDifference a z) *
      (a ^ 2 * (Q 0 0 - Q 0 1 - Q 1 0 + Q 1 1) - a * (Q 0 0 - Q 1 1)) / 2 := by
  classical
  simp only [exp_test_first, exp_test_second, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_two]
  have h₀ : signedDifference a (Pi.single (0 : Fin 2) 1) = a := by
    simp [signedDifference_apply]
  have h₁ : signedDifference a (Pi.single (1 : Fin 2) 1) = -a := by
    simp [signedDifference_apply]
  rw [h₀, h₁]
  ring

private theorem abs_drift_le {a e b d R : ℝ} (he : 0 ≤ e)
    (hb : |b| ≤ R) (hd : |d| ≤ R) :
    |e * (a ^ 2 * b - a * d) / 2| ≤ ((a ^ 2 + |a|) * R / 2) * e := by
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg he]
  have h := (abs_sub (a ^ 2 * b) (a * d))
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)] at h
  have hh := h.trans (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg a))
    (mul_le_mul_of_nonneg_left hd (abs_nonneg a)))
  calc
    _ ≤ e * (a ^ 2 * R + |a| * R) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh he) (by norm_num)
    _ = _ := by ring

/-- Bounding the integrated coefficient by one half closes the exponential estimate directly. -/
private theorem exp_bound_of_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) (E D : ℝ → Ω → ℝ)
    {k : ℝ → ℝ} (hk : Continuous k) (hk0 : ∀ t, 0 ≤ k t)
    (hkT : (∫ t in (0 : ℝ)..T, k t) ≤ 1 / 2)
    (hi : Integrable (fun p : ℝ × Ω => D p.1 p.2) ((volume.restrict (Icc 0 T)).prod P))
    (hE : ∀ t ∈ Icc 0 T, Integrable (E t) P ∧
      ∫ ω, E t ω ∂P = 1 + ∫ r in (0 : ℝ)..t, ∫ ω, D r ω ∂P)
    (hD : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, |D t ω| ≤ k t * E t ω) :
    (∫ ω, E T ω ∂P) ≤ 2 := by
  let f (t : ℝ) := ∫ ω, D t ω ∂P
  have hf : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi.integral_prod_left
  let M := 1 + ∫ t in (0 : ℝ)..T, |f t|
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ ω, E t ω ∂P) ≤ M := by
    rw [(hE t ht).2]
    apply add_le_add_right
    exact (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ (fun _ => abs_nonneg _)) hf.abs))
  have hfM : ∀ᵐ t ∂volume.restrict (Icc 0 T), |f t| ≤ M * k t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hi.prod_right_ae] with t ht htD
    have htE := (hE t ht).1
    calc
      |f t| ≤ ∫ ω, |D t ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, k t * E t ω ∂P := integral_mono_ae htD.abs (htE.const_mul _) (hD t ht)
      _ = k t * ∫ ω, E t ω ∂P := integral_const_mul _ _
      _ ≤ M * k t := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hm t ht) (hk0 t)
  have hM : 0 ≤ M := by
    have hnon := intervalIntegral.integral_nonneg (μ := volume) hT (fun t _ => abs_nonneg (f t))
    linarith
  have hle : (∫ t in (0 : ℝ)..T, |f t|) ≤ M * ∫ t in (0 : ℝ)..T, k t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_ae_restrict hT hf.abs
      ((continuous_const.mul hk).intervalIntegrable _ _) hfM
  have hM2 : M ≤ 2 := by
    have hh := hle.trans (mul_le_mul_of_nonneg_left hkT hM)
    linarith only [hh, show M = 1 + ∫ t in (0 : ℝ)..T, |f t| from rfl]
  exact (hm T ⟨hT, le_rfl⟩).trans hM2

private theorem integral_exp_remaining {S T c : ℝ} (hTS : T < S) (hc : 0 < c) :
    (∫ t in (0 : ℝ)..T, Real.exp (-c * (S - t))) ≤ c⁻¹ := by
  have he (t : ℝ) :
      HasDerivAt (fun r => c⁻¹ * Real.exp (-c * (S - r))) (Real.exp (-c * (S - t))) t := by
    have hh := (((hasDerivAt_const t S).sub (hasDerivAt_id t)).const_mul (-c)).exp.const_mul c⁻¹
    convert hh using 1
    · funext r
      dsimp only [Pi.sub_apply, id_eq]
    · change Real.exp (-c * (S - t)) = c⁻¹ * (Real.exp (-c * (S - t)) * (-c * (0 - 1)))
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    ((show Continuous (fun t => Real.exp (-c * (S - t))) by fun_prop).intervalIntegrable _ _)]
  have heT : Real.exp (-c * (S - T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := mul_nonneg (inv_nonneg.mpr hc.le) (Real.exp_pos (-c * (S - 0))).le
  linarith only [he0, mul_le_mul_of_nonneg_left heT (inv_nonneg.mpr hc.le)]

/-- The expected exponential of the increment of either signed difference. -/
public theorem exp_increment (hV : ValueDriftCentres.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hpair : ∀ s : ℝ, 0 < s → ∀ h : Height, IsPeriodic l h → ∀ x y : Plane,
      let m := maximiser s h x
      let n := maximiser s h y
      let Q := pairing η d v l
      |Q m m - Q m n - Q n m + Q n n| ≤ B * v * Real.exp (-c * s) ∧
      |Q m m - Q n n| ≤ B * v * Real.exp (-c * s))
    {a : ℝ} (ha : (a ^ 2 + |a|) * B * v ≤ c)
    {h : Height} (hh : IsPeriodic l h) (x y : Plane) {S T : ℝ}
    (hT : 0 ≤ T) (hTS : T < S) :
    let E := fun ω => Real.exp (a *
      (valueAlong η d v ξ S T h x ω - valueAlong η d v ξ S T h y ω))
    Integrable E P ∧ (∫ ω, E ω ∂P) ≤ 2 := by
  let X : Fin 2 → Plane := ![x, y]
  let A := signedDifference a
  let Y (t : ℝ) (ω : Ω) (i : Fin 2) := valueAlong η d v ξ S t h (X i) ω
  let E (t : ℝ) (ω : Ω) := Real.exp (A (Y t ω))
  let m (t : ℝ) (ω : Ω) (i : Fin 2) := maximiser (S - t) (flow η d v ξ 0 t h ω) (X i)
  let Q (t : ℝ) (ω : Ω) (i j : Fin 2) := pairing η d v l (m t ω i) (m t ω j)
  let D (t : ℝ) (ω : Ω) :=
    ((∑ i, ∑ j, iteratedFDeriv ℝ 2 (Real.exp ∘ A) (Y t ω)
      ![Pi.single i 1, Pi.single j 1] * Q t ω i j) -
      ∑ i, fderiv ℝ (Real.exp ∘ A) (Y t ω) (Pi.single i 1) * Q t ω i i) / 2
  have htV (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (E t) P ∧
      Integrable (fun p : ℝ × Ω => D p.1 p.2) ((volume.restrict (Icc 0 t)).prod P) ∧
      ∫ ω, E t ω ∂P = 1 + ∫ r in (0 : ℝ)..t, ∫ ω, D r ω ∂P := by
    simpa only [Function.comp_apply, map_zero, Real.exp_zero] using
      hV η d v l hd hv hdl hlt Ω P ξ hξ h hh 2 X S t ht.1 (ht.2.trans_lt hTS)
        (Real.exp ∘ A) (exp_test_contDiff A) (exp_test_growth A)
  let K := (a ^ 2 + |a|) * B * v / 2
  have hK : 0 ≤ K := by positivity
  let k (t : ℝ) := K * Real.exp (-c * (S - t))
  have hki : (∫ t in (0 : ℝ)..T, k t) ≤ 1 / 2 := by
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_exp_remaining hTS hc) hK).trans
      (by dsimp only [K]; rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_le_iff₀ (by norm_num)]
          rw [div_le_iff₀ hc]; linarith only [ha])
  have hdE (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ω ∂P, |D t ω| ≤ k t * E t ω := by
    filter_upwards [(flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.1).2.2.1]
      with ω hω
    have hb := hpair (S - t) (sub_pos.mpr (ht.2.trans_lt hTS)) _ (hω h hh).1 x y
    have hD : D t ω = _ := exp_drift a (Y t ω) (Q t ω)
    rw [hD]
    convert abs_drift_le (a := a) (Real.exp_pos (A (Y t ω))).le hb.1 hb.2 using 1
    · rfl
    · dsimp only [k, K, E]
      ring
  have hE := htV T ⟨hT, le_rfl⟩
  have hbound := exp_bound_of_drift hT E D (k := k) (by dsimp only [k]; fun_prop)
    (fun t => mul_nonneg hK (Real.exp_pos _).le) hki hE.2.1
    (fun t ht => ⟨(htV t ht).1, (htV t ht).2.2⟩) hdE
  exact ⟨hE.1, hbound⟩

end KPZ.Foundations.SmallStrengthProof
