module

public import SigmaModel.Proofs.Entropy.KL.BoundedTests
public import SigmaModel.Statements.Entropy.Relative

/-!
# Reverse variational inequality (P2:L5346–5350)
Truncate the logarithm of the Radon–Nikodym derivative, including at zero density.
Fatou's lemma applies even to infinite relative entropy.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.EntropyKL

private noncomputable def clipDensity (n : ℕ) (r : ℝ) : ℝ :=
  max (Real.exp (-(n : ℝ))) (min (Real.exp n) r)

private theorem clip_pos (n : ℕ) (r : ℝ) : 0 < clipDensity n r :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

private theorem clip_log_bound (n : ℕ) (r : ℝ) :
    |Real.log (clipDensity n r)| ≤ n := by
  apply abs_le.mpr
  constructor
  · rw [← Real.log_exp (-(n : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) (le_max_left _ _)
  · rw [Real.log_le_iff_le_exp (clip_pos n r)]
    apply max_le
    · exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · exact min_le_left _ _

private theorem clip_dual_nonneg (n : ℕ) (r : ℝ) :
    0 ≤ r * Real.log (clipDensity n r) - Real.exp (Real.log (clipDensity n r)) + 1 := by
  let s := clipDensity n r
  have hs := clip_pos n r
  change 0 ≤ r * Real.log s - Real.exp (Real.log s) + 1
  rw [Real.exp_log hs]
  have hkl := klFun_nonneg hs.le
  rw [klFun_apply] at hkl
  suffices 0 ≤ (r - s) * Real.log s by nlinarith
  by_cases hlo : r ≤ Real.exp (-(n : ℝ))
  · have he : s = Real.exp (-(n : ℝ)) := by
      exact max_eq_left ((min_le_right _ _).trans hlo)
    rw [he, Real.log_exp]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlo) (neg_nonpos.mpr (Nat.cast_nonneg n))
  by_cases hhi : Real.exp (n : ℝ) ≤ r
  · have he : s = Real.exp (n : ℝ) := by
      unfold s clipDensity
      rw [min_eq_left hhi,
        max_eq_right (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
    rw [he, Real.log_exp]
    exact mul_nonneg (sub_nonneg.mpr hhi) (by positivity)
  have he : s = r := by
    unfold s clipDensity
    rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]
  simp [he]

private theorem clip_dual_limit (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      (r * Real.log (clipDensity n r) - Real.exp (Real.log (clipDensity n r)) + 1))
      atTop (𝓝 (ENNReal.ofReal (klFun r))) := by
  by_cases hz : r = 0
  · subst r
    have he (n : ℕ) : clipDensity n 0 = Real.exp (-(n : ℝ)) := by
      unfold clipDensity
      rw [min_eq_right (Real.exp_pos _).le, max_eq_left (Real.exp_pos _).le]
    simp only [he, zero_mul, Real.log_exp, klFun_zero]
    have ht : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h : Tendsto (fun n : ℕ => 0 - Real.exp (-(n : ℝ)) + 1) atTop (𝓝 1) := by
      have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      simpa using (hzero.sub ht).add_const (1 : ℝ)
    exact (ENNReal.continuous_ofReal.tendsto _).comp h
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have he : (fun n : ℕ => ENNReal.ofReal
      (r * Real.log (clipDensity n r) - Real.exp (Real.log (clipDensity n r)) + 1))
      =ᶠ[atTop] fun _ => ENNReal.ofReal (klFun r) := by
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))
      |Real.log r|)] with n hn
    have hbound := abs_le.mp hn
    have hlo : Real.exp (-(n : ℝ)) ≤ r := by
      rw [← Real.exp_log hp]
      exact Real.exp_le_exp.mpr hbound.1
    have hhi : r ≤ Real.exp (n : ℝ) := by
      rw [← Real.exp_log hp]
      exact Real.exp_le_exp.mpr hbound.2
    rw [clipDensity, min_eq_right hhi, max_eq_right hlo, Real.exp_log hp, klFun_apply]
    congr 1
    ring
  exact (tendsto_congr' he).mpr tendsto_const_nhds

private theorem dual_integral {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : μ ≪ ν) (n : ℕ) :
    let r := fun x => (μ.rnDeriv ν x).toReal
    let f := fun x => Real.log (clipDensity n (r x))
    (∫⁻ x, ENNReal.ofReal (r x * f x - Real.exp (f x) + 1) ∂ν) ≤
      ENNReal.ofReal ((∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν)) := by
  dsimp only
  let r := fun x => (μ.rnDeriv ν x).toReal
  let f := fun x => Real.log (clipDensity n (r x))
  change (∫⁻ x, ENNReal.ofReal (r x * f x - Real.exp (f x) + 1) ∂ν) ≤ _
  have hr : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf : Measurable f := Real.measurable_log.comp
    (measurable_const.max (measurable_const.min hr))
  have hb (x : X) : |f x| ≤ n := clip_log_bound n _
  have hi := integrable_bounded μ hf hb
  have he := integrable_exp_bounded ν hf (fun x => (le_abs_self _).trans (hb x))
  have hrf : Integrable (fun x => r x * f x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hac).2 hi
  have hF : Integrable (fun x => r x * f x - Real.exp (f x) + 1) ν :=
    (hrf.sub he).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hF
    (Eventually.of_forall fun x => clip_dual_nonneg n (r x))]
  change ENNReal.ofReal (∫ x, r x * f x - Real.exp (f x) + 1 ∂ν) ≤
    ENNReal.ofReal ((∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν))
  have hsum := integral_add (f := fun x => r x * f x - Real.exp (f x))
    (g := fun _ => (1 : ℝ)) (hrf.sub he) (integrable_const _)
  rw [hsum, integral_sub hrf he, integral_toReal_rnDeriv_mul hac]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  apply ENNReal.ofReal_le_ofReal
  have hlog := Real.log_le_sub_one_of_pos (integral_exp_pos he)
  linarith

private theorem ac_approx {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : μ ≪ ν) (b : ℝ≥0∞) (hb : b < klDiv μ ν) :
    ∃ (f : X → ℝ) (M : ℝ), Measurable f ∧ (∀ x, |f x| ≤ M) ∧
      b < ENNReal.ofReal ((∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν)) := by
  let r := fun x => (μ.rnDeriv ν x).toReal
  let f := fun (n : ℕ) (x : X) => Real.log (clipDensity n (r x))
  let F := fun (n : ℕ) (x : X) => ENNReal.ofReal (r x * f n x - Real.exp (f n x) + 1)
  have hr : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf (n : ℕ) : Measurable (f n) := Real.measurable_log.comp
    (measurable_const.max (measurable_const.min hr))
  have hF (n : ℕ) : Measurable (F n) := by
    exact (((hr.mul (hf n)).sub (Real.measurable_exp.comp (hf n))).add_const _).ennreal_ofReal
  have hlim (x : X) : liminf (fun n => F n x) atTop = ENNReal.ofReal (klFun (r x)) :=
    (clip_dual_limit (r x) ENNReal.toReal_nonneg).liminf_eq
  have hfatou := lintegral_liminf_le (μ := ν) (u := atTop) hF
  simp_rw [hlim] at hfatou
  rw [klDiv_eq_lintegral_klFun_of_ac hac] at hb
  change b < ∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂ν at hb
  by_contra! h
  have hle (n : ℕ) : (∫⁻ x, F n x ∂ν) ≤ b :=
    (dual_integral μ ν hac n).trans (h (f n) n (hf n) (fun x => clip_log_bound n (r x)))
  have hlimle : liminf (fun n => ∫⁻ x, F n x ∂ν) atTop ≤ b :=
    liminf_le_of_frequently_le' (Eventually.of_forall hle).frequently
  exact (not_lt_of_ge (hfatou.trans hlimle)) hb

private theorem singular_approx {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : ¬ μ ≪ ν) (b : ℝ≥0∞) (hb : b < klDiv μ ν) :
    ∃ (f : X → ℝ) (M : ℝ), Measurable f ∧ (∀ x, |f x| ≤ M) ∧
      b < ENNReal.ofReal ((∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν)) := by
  classical
  unfold Measure.AbsolutelyContinuous at hac
  push Not at hac
  obtain ⟨S, hνS, hμS⟩ := hac
  let A := toMeasurable ν S
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hν : ν A = 0 := by rwa [measure_toMeasurable]
  have hμ : μ A ≠ 0 := fun hz => hμS (measure_mono_null (subset_toMeasurable _ _) hz)
  have hpos : 0 < μ.real A := by
    exact ENNReal.toReal_pos hμ (measure_ne_top μ A)
  let M := (b.toReal + 1) / μ.real A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let f : X → ℝ := A.indicator (fun _ => M)
  refine ⟨f, M, measurable_const.indicator hA, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ A <;> simp [f, hx, abs_of_nonneg hM, hM]
  · have hνae : ∀ᵐ x ∂ν, x ∉ A := ae_iff.mpr (by simpa using hν)
    have he : (∫ x, Real.exp (f x) ∂ν) = 1 := by
      calc
        _ = ∫ _ : X, (1 : ℝ) ∂ν := by
          apply integral_congr_ae
          filter_upwards [hνae] with x hx
          simp [f, hx]
        _ = 1 := by simp
    have hfi : (∫ x, f x ∂μ) = b.toReal + 1 := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul]
      dsimp [M]
      field_simp
    rw [he, hfi, Real.log_one, sub_zero]
    conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < b.toReal + 1)).2 (by linarith)

end SigmaModel.EntropyKL

namespace SigmaModel

theorem EntropyVariationalApprox.proof : EntropyVariationalApprox.Stmt := by
  intro X _ μ ν _ _ b hb
  by_cases hac : μ ≪ ν
  · exact EntropyKL.ac_approx μ ν hac b hb
  · exact EntropyKL.singular_approx μ ν hac b hb

end SigmaModel
