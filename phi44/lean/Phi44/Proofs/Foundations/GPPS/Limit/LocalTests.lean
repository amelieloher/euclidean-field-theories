module

public import Phi44.Statements.S9.GibbsMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Passing moment convergence to continuous tests with a uniform square bound -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

private theorem polyBounded_of_bound {V : Finset Site} {f : (V → ℝ) → ℝ}
    (C : ℝ) (h : ∀ z, |f z| ≤ C) : PolyBounded f :=
  ⟨C, 0, fun z => by simpa only [pow_zero, mul_one] using h z⟩

public theorem square_bound_at_limit {μ : ℕ → Measure Field} {ν : Measure Field}
    (hc : ConvergesLocallyWithMoments μ ν) {V : Finset Site} {f : (V → ℝ) → ℝ}
    (hf : Continuous f) {B : ℝ}
    (hb : ∀ᶠ n in atTop,
      (∫⁻ φ, ENNReal.ofReal (f (restrictTo V φ) ^ 2) ∂μ n) ≤ ENNReal.ofReal B) :
    (∫⁻ φ, ENNReal.ofReal (f (restrictTo V φ) ^ 2) ∂ν) ≤ ENNReal.ofReal B := by
  let c (k : ℕ) (z : V → ℝ) := min (f z ^ 2) (k : ℝ)
  have hc' (k : ℕ) : Continuous (c k) := (hf.pow 2).min continuous_const
  have hc0 (k : ℕ) (z : V → ℝ) : 0 ≤ c k z := le_min (sq_nonneg _) (Nat.cast_nonneg _)
  have hcb (k : ℕ) : PolyBounded (c k) :=
    polyBounded_of_bound k fun z => by rw [abs_of_nonneg (hc0 k z)]; exact min_le_right _ _
  have hi (k : ℕ) := hc V (c k) (hc' k) (hcb k)
  have he (k : ℕ) (m : Measure Field)
      (hm : Integrable (fun φ => c k (restrictTo V φ)) m) :
      ENNReal.ofReal (∫ φ, c k (restrictTo V φ) ∂m) =
        ∫⁻ φ, ENNReal.ofReal (c k (restrictTo V φ)) ∂m :=
    ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun φ => hc0 k _)
  have hbk (k : ℕ) : (∫⁻ φ, ENNReal.ofReal (c k (restrictTo V φ)) ∂ν) ≤ ENNReal.ofReal B := by
    rw [← he k _ (hi k).1]
    refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hi k).2.2) ?_
    filter_upwards [hb, (hi k).2.1] with n hn hin
    change ENNReal.ofReal (∫ φ, c k (restrictTo V φ) ∂μ n) ≤ ENNReal.ofReal B
    rw [he k _ hin]
    exact (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hn
  have hsup (φ : Field) : (⨆ k : ℕ, ENNReal.ofReal (c k (restrictTo V φ))) =
      ENNReal.ofReal (f (restrictTo V φ) ^ 2) := by
    refine le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (f (restrictTo V φ) ^ 2)
    exact le_iSup_of_le k (by dsimp only [c]; rw [min_eq_left hk])
  simp_rw [← hsup]
  rw [lintegral_iSup]
  · exact iSup_le hbk
  · intro k
    exact ENNReal.measurable_ofReal.comp ((hc' k).measurable.comp
      (Measurable.of_eval fun x => measurable_pi_apply x.val))
  · intro j k hj φ
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hj))

private theorem integrable_of_square_bound {μ : Measure Field} [IsFiniteMeasure μ]
    {F : Field → ℝ} (hF : Measurable F) {B : ℝ}
    (hb : (∫⁻ φ, ENNReal.ofReal (F φ ^ 2) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable F μ ∧ Integrable (fun φ => F φ ^ 2) μ := by
  have hs : Integrable (fun φ => F φ ^ 2) μ := by
    refine ⟨(hF.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun φ => sq_nonneg (F φ))]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨((integrable_const (1 : ℝ)).add hs).mono' hF.aestronglyMeasurable (ae_of_all _ fun φ => ?_), hs⟩
  change ‖F φ‖ ≤ 1 + F φ ^ 2
  rw [Real.norm_eq_abs]
  by_cases hn : 0 ≤ F φ
  · rw [abs_of_nonneg hn]
    nlinarith only [sq_nonneg (F φ - 1 / 2)]
  · rw [abs_of_nonpos (le_of_not_ge hn)]
    nlinarith only [sq_nonneg (F φ + 1 / 2)]

private noncomputable def truncate (ε t : ℝ) : ℝ := t / (1 + ε * |t|)

private theorem truncate_pos_denom {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    0 < 1 + ε * |t| := by positivity

private theorem truncate_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |truncate ε t| ≤ ε⁻¹ := by
  unfold truncate
  rw [abs_div, abs_of_pos (truncate_pos_denom hε.le _),
    div_le_iff₀ (truncate_pos_denom hε.le _)]
  rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  exact le_add_of_nonneg_left (inv_nonneg.mpr hε.le)

private theorem truncate_error {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    |t - truncate ε t| ≤ ε * t ^ 2 := by
  have hpos := truncate_pos_denom hε t
  have he : t - truncate ε t = (ε * t * |t|) / (1 + ε * |t|) := by
    unfold truncate
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hpos, abs_mul, abs_mul, abs_of_nonneg hε, abs_abs,
    mul_assoc, ← pow_two, sq_abs]
  apply div_le_self (by positivity)
  exact le_add_of_nonneg_right (by positivity)

private theorem integral_truncate_error {μ : Measure Field} [IsFiniteMeasure μ]
    {F : Field → ℝ} (hF : Measurable F) {B ε : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (hb : (∫⁻ φ, ENNReal.ofReal (F φ ^ 2) ∂μ) ≤ ENNReal.ofReal B) :
    |(∫ φ, F φ ∂μ) - ∫ φ, truncate ε (F φ) ∂μ| ≤ ε * B := by
  obtain ⟨hint, hsq⟩ := integrable_of_square_bound hF hb
  have hfcont : Continuous (truncate ε) := by
    unfold truncate
    refine continuous_id.div ?_ (fun t => (truncate_pos_denom hε.le t).ne')
    exact continuous_const.add (continuous_abs.const_mul ε)
  have htr : Integrable (fun φ => truncate ε (F φ)) μ :=
    Integrable.of_bound (hfcont.measurable.comp hF).aestronglyMeasurable _ <|
      ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact truncate_bound hε (F φ)
  have hsle : (∫ φ, F φ ^ 2 ∂μ) ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB,
      ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun φ => sq_nonneg (F φ))]
    exact hb
  rw [← integral_sub hint htr, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ φ, ‖F φ - truncate ε (F φ)‖ ∂μ) ≤ ∫ φ, ε * F φ ^ 2 ∂μ := by
      exact integral_mono (hint.sub htr).norm (hsq.const_mul ε)
        (fun φ => by rw [Real.norm_eq_abs]; exact truncate_error hε.le (F φ))
    _ = ε * ∫ φ, F φ ^ 2 ∂μ := integral_const_mul ε _
    _ ≤ ε * B := mul_le_mul_of_nonneg_left hsle hε.le

/-- Bounded local truncations and a uniform second moment give convergence
of a continuous local test, including integrability under the limit law. -/
public theorem local_test_limit_of_square_bound
    {μ : ℕ → Measure Field} {ν : Measure Field}
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hc : ConvergesLocallyWithMoments μ ν) {V : Finset Site} {f : (V → ℝ) → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ n in atTop,
      (∫⁻ φ, ENNReal.ofReal (f (restrictTo V φ) ^ 2) ∂μ n) ≤ ENNReal.ofReal B) :
    Integrable (fun φ => f (restrictTo V φ)) ν ∧
    (∀ᶠ n in atTop, Integrable (fun φ => f (restrictTo V φ)) (μ n)) ∧
    Tendsto (fun n => ∫ φ, f (restrictTo V φ) ∂μ n) atTop
      (𝓝 (∫ φ, f (restrictTo V φ) ∂ν)) := by
  have hF : Measurable (fun φ => f (restrictTo V φ)) :=
    hf.measurable.comp (Measurable.of_eval fun x => measurable_pi_apply x.val)
  have hν := square_bound_at_limit hc hf hb
  refine ⟨(integrable_of_square_bound hF hν).1,
    hb.mono (fun _ hn => (integrable_of_square_bound hF hn).1), ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ / (4 * (B + 1))
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hsmall : ε * B < δ / 4 := by
    have hm : ε * (B + 1) = δ / 4 := by dsimp [ε]; field_simp
    linarith only [hm, hε]
  have hcont : Continuous (fun z => truncate ε (f z)) := by
    unfold truncate
    exact hf.div (continuous_const.add (hf.abs.const_mul ε))
      (fun z => (truncate_pos_denom hε.le (f z)).ne')
  have ht := (hc V _ hcont (polyBounded_of_bound ε⁻¹ fun z => truncate_bound hε (f z))).2.2
  filter_upwards [hb, Metric.tendsto_nhds.mp ht (δ / 4) (by positivity)] with n hn ht'
  have hn' := integral_truncate_error hF hε hB hn
  have hν' := integral_truncate_error hF hε hB hν
  rw [Real.dist_eq] at ht' ⊢
  let x := ∫ φ, f (restrictTo V φ) ∂μ n
  let y := ∫ φ, f (restrictTo V φ) ∂ν
  let x' := ∫ φ, truncate ε (f (restrictTo V φ)) ∂μ n
  let y' := ∫ φ, truncate ε (f (restrictTo V φ)) ∂ν
  change |x - y| < δ
  have htriangle : |x - y| ≤ |x - x'| + |x' - y'| + |y - y'| := by
    have he : x - y = (x - x') + (x' - y') + (y' - y) := by ring
    calc
      |x - y| = |(x - x') + (x' - y') + (y' - y)| := congrArg abs he
      _ ≤ |(x - x') + (x' - y')| + |y' - y| := abs_add_le _ _
      _ ≤ |x - x'| + |x' - y'| + |y - y'| := by
        rw [abs_sub_comm y' y]
        gcongr
        exact abs_add_le (x - x') (x' - y')
  change |x - x'| ≤ ε * B at hn'
  change |y - y'| ≤ ε * B at hν'
  change |x' - y'| < δ / 4 at ht'
  linarith only [htriangle, hn', hν', ht', hsmall, hδ]

end Phi44.Proofs.GPPSLimit
