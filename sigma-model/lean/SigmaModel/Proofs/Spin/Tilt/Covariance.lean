module

public import SigmaModel.Statements.Spin.CovarianceExpansion
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# SpinCovarianceTilt

The covariance expansion at L3678–L3687 follows from the uniform Taylor bound for the
normalized density, as also used for the mean at L3483–L3487, and parity of the tests.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

noncomputable section

namespace SpinCovarianceTilt

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def Bounded {V : Type} [NormedAddCommGroup V] (f : X → V) (M : ℝ) : Prop :=
  StronglyMeasurable f ∧ ∀ z, ‖f z‖ ≤ M

private lemma Bounded.integrable {V : Type} [NormedAddCommGroup V] {f : X → V} {M : ℝ}
    (hf : Bounded f M) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable M (ae_of_all μ hf.2)

private lemma integral_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → V} {M : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ M) : ‖∫ z, f z ∂μ‖ ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (ae_of_all μ hf)

private def centered {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure X) (f : X → V) : X → V :=
  fun z => f z - ∫ x, f x ∂μ

private lemma Bounded.centered {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → V} {M : ℝ} (hf : Bounded f M) : Bounded (centered μ f) (2 * M) := by
  refine ⟨hf.1.sub stronglyMeasurable_const, fun z => ?_⟩
  exact (norm_sub_le _ _).trans (by linarith [hf.2 z, integral_bound μ hf.2])

private lemma Bounded.inner {f h : X → E} {M N : ℝ}
    (hf : Bounded f M) (hh : Bounded h N) : Bounded (fun z => inner ℝ (f z) (h z)) (M * N) :=
  ⟨hf.1.inner hh.1, fun z => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hf.2 z) (hh.2 z) (norm_nonneg _) ((norm_nonneg _).trans (hf.2 z)))⟩

private lemma Bounded.smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : X → ℝ} {f : X → V} {R M : ℝ} (hr : Bounded r R) (hf : Bounded f M) :
    Bounded (fun z => r z • f z) (R * M) :=
  ⟨hr.1.smul hf.1, fun z => by
    rw [norm_smul]
    exact mul_le_mul (hr.2 z) (hf.2 z) (norm_nonneg _) ((norm_nonneg _).trans (hr.2 z))⟩

private lemma Bounded.mul {r f : X → ℝ} {R M : ℝ} (hr : Bounded r R) (hf : Bounded f M) :
    Bounded (fun z => r z * f z) (R * M) :=
  hr.smul hf

private lemma integral_centered {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → V}
    (hf : Integrable f μ) : (∫ z, centered μ f z ∂μ) = 0 := by
  simp [centered, integral_sub hf (integrable_const _)]

private def density (μ : Measure X) (W : X → ℝ) (z : X) : ℝ :=
  Real.exp (-W z) / ∫ x, Real.exp (-W x) ∂μ

/-- Normalize the exponential after its pointwise first-order expansion. -/
private lemma density_bounds (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X → ℝ} {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hW : Bounded W b) :
    Integrable (fun z => Real.exp (-W z)) μ ∧
    Bounded (fun z => density μ W z - 1) (12 * b) ∧
    Bounded (fun z => density μ W z - 1 + centered μ W z) (18 * b ^ 2) := by
  let D : X → ℝ := fun z => Real.exp (-W z)
  let Z : ℝ := ∫ z, D z ∂μ
  let r : X → ℝ := fun z => D z - 1 + W z
  have hDmeas : StronglyMeasurable D := hW.1.measurable.neg.exp.stronglyMeasurable
  have hD : Bounded D 3 := ⟨hDmeas, fun z => by
    rw [Real.norm_eq_abs, show D z = Real.exp (-W z) from rfl, Real.abs_exp]
    exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hW.2 z)).1])).trans
      Real.exp_one_lt_three.le⟩
  have hZ : 1 / 3 ≤ Z := by
    have hlower : ∀ z, Real.exp (-1) ≤ D z := fun z =>
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hW.2 z)).2])
    have h₁ : Real.exp (-1) ≤ Z := by
      simpa using integral_mono (integrable_const (Real.exp (-1))) (hD.integrable μ) hlower
    apply le_trans _ h₁
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
  have hZpos : 0 < Z := by linarith
  have hD₁ (z : X) : |D z - 1| ≤ 2 * b := by
    have hz : |-W z| ≤ b := by simpa [Real.norm_eq_abs] using hW.2 z
    exact (Real.abs_exp_sub_one_le (hz.trans hb₁)).trans (by linarith)
  have hZ₁ : |Z - 1| ≤ 2 * b := by
    have h : ‖∫ z, D z - 1 ∂μ‖ ≤ 2 * b :=
      integral_bound μ (fun z => by simpa only [Real.norm_eq_abs] using hD₁ z)
    simpa [Z, integral_sub (hD.integrable μ) (integrable_const (1 : ℝ)),
      Real.norm_eq_abs] using h
  have hr : Bounded r (b ^ 2) := by
    refine ⟨(hDmeas.sub stronglyMeasurable_const).add hW.1, fun z => ?_⟩
    have hz : |-W z| ≤ b := by simpa [Real.norm_eq_abs] using hW.2 z
    have h := Real.abs_exp_sub_one_sub_id_le (hz.trans hb₁)
    rw [← sq_abs] at h
    simpa [r, D, sub_neg_eq_add, Real.norm_eq_abs] using h.trans (by gcongr)
  have hrmean : (∫ z, r z ∂μ) = Z - 1 + ∫ z, W z ∂μ := by
    dsimp only [r]
    have hDsub : Integrable (fun z => D z - 1) μ :=
      (hD.integrable μ).sub (integrable_const _)
    rw [integral_add hDsub (hW.integrable μ),
      integral_sub (hD.integrable μ) (integrable_const _), integral_const]
    simp [Z]
  have hρ : StronglyMeasurable (density μ W) :=
    (hDmeas.measurable.div measurable_const).stronglyMeasurable
  refine ⟨hD.integrable μ, ⟨hρ.sub stronglyMeasurable_const, fun z => ?_⟩,
    ⟨(hρ.sub stronglyMeasurable_const).add (hW.centered μ).1, fun z => ?_⟩⟩
  · have h : |D z - Z| ≤ 4 * b := by
      calc
        |D z - Z| = |(D z - 1) - (Z - 1)| := by ring_nf
        _ ≤ |D z - 1| + |Z - 1| := abs_sub _ _
        _ ≤ _ := by linarith [hD₁ z, hZ₁]
    simp only [Real.norm_eq_abs]
    rw [show density μ W z - 1 = (D z - Z) / Z by
      change D z / Z - 1 = _
      field_simp, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    exact h.trans (by nlinarith)
  · have hcenter : |centered μ W z| ≤ 2 * b := (hW.centered μ).2 z
    have hprod : |centered μ W z * (Z - 1)| ≤ 4 * b ^ 2 := by
      rw [abs_mul, show 4 * b ^ 2 = (2 * b) * (2 * b) by ring]
      exact mul_le_mul hcenter hZ₁ (abs_nonneg _) (by positivity)
    have hid : density μ W z - 1 + centered μ W z =
        ((r z - ∫ x, r x ∂μ) + centered μ W z * (Z - 1)) / Z := by
      rw [hrmean]
      change D z / Z - 1 + (W z - ∫ x, W x ∂μ) = _
      dsimp only [r, centered]
      field_simp
      ring
    simp only [Real.norm_eq_abs]
    rw [hid, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    have hdiff : |r z - ∫ x, r x ∂μ| ≤ 2 * b ^ 2 := (hr.centered μ).2 z
    exact (abs_add_le _ _).trans (by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hZ)])

private lemma centered_sub_const (μ : Measure X) [IsProbabilityMeasure μ] [CompleteSpace E]
    {f : X → E} (hf : Integrable f μ) (e : E) :
    centered μ (fun z => f z - e) = centered μ f := by
  funext z
  simp only [centered, integral_sub hf (integrable_const e), integral_const,
    probReal_univ, one_smul]
  abel

private lemma covariance_eq (μ : Measure X) [IsProbabilityMeasure μ] [CompleteSpace E]
    {f h : X → E} {M N : ℝ} (hf : Bounded f M) (hh : Bounded h N) :
    spinContractedCovariance μ f h =
      (∫ z, inner ℝ (f z) (h z) ∂μ) - inner ℝ (∫ z, f z ∂μ) (∫ z, h z ∂μ) := by
  let a := ∫ z, f z ∂μ
  let b := ∫ z, h z ∂μ
  have ha : Bounded (fun _ : X => a) ‖a‖ := ⟨stronglyMeasurable_const, fun _ => le_rfl⟩
  have hb : Bounded (fun _ : X => b) ‖b‖ := ⟨stronglyMeasurable_const, fun _ => le_rfl⟩
  have hs : (∫ z, inner ℝ (f z) b ∂μ) = inner ℝ a b := by
    rw [real_inner_comm b a, ← integral_inner (hf.integrable μ)]
    exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
  change (∫ z, inner ℝ (f z - a) (h z - b) ∂μ) = _
  simp only [inner_sub_left, inner_sub_right]
  have h₁ := (hf.inner hh).integrable μ
  have h₂ := (hf.inner hb).integrable μ
  have h₃ := (ha.inner hh).integrable μ
  have h₄ := (ha.inner hb).integrable μ
  have h₁₃ : Integrable (fun z => inner ℝ (f z) (h z) - inner ℝ a (h z)) μ := h₁.sub h₃
  have h₂₄ : Integrable (fun z => inner ℝ (f z) b - inner ℝ a b) μ := h₂.sub h₄
  rw [integral_sub h₁₃ h₂₄, integral_sub h₁ h₃, integral_sub h₂ h₄,
    integral_inner (hh.integrable μ), hs]
  simp [a, b]

private lemma tilted_centered_mean (μ : Measure X) [IsProbabilityMeasure μ] [CompleteSpace E]
    {W : X → ℝ} {f : X → E} {R M : ℝ} (hf : Bounded f M)
    (hρ : Bounded (fun z => density μ W z - 1) R) :
    ‖∫ z, centered μ f z ∂μ.tilted (fun z => -W z)‖ ≤ R * (2 * M) := by
  let F := centered μ f
  have hF : Bounded F (2 * M) := hf.centered μ
  have hprod := hρ.smul hF
  rw [integral_tilted]
  change ‖∫ z, density μ W z • F z ∂μ‖ ≤ _
  simp_rw [show ∀ z, density μ W z • F z = (density μ W z - 1) • F z + F z by
    intro z
    simp [sub_smul]]
  rw [integral_add (hprod.integrable μ) (hF.integrable μ),
    integral_centered μ (hf.integrable μ), add_zero]
  exact integral_bound μ hprod.2

/-- Center with respect to the base law and bound the product of the two tilted means. -/
private lemma tilted_covariance_error (μ : Measure X) [IsProbabilityMeasure μ] [CompleteSpace E]
    {W w : X → ℝ} {f h : X → E} {b M N : ℝ}
    (hexp : Integrable (fun z => Real.exp (-W z)) μ)
    (hf : Bounded f M) (hh : Bounded h N) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hρ : Bounded (fun z => density μ W z - 1) (12 * b))
    (hw : StronglyMeasurable w) (herr : ∀ z, |density μ W z - w z| ≤ 20 * b ^ 2) :
    |spinContractedCovariance (μ.tilted (fun z => -W z)) f h -
      ∫ z, w z * inner ℝ (centered μ f z) (centered μ h z) ∂μ| ≤ 656 * M * N * b ^ 2 := by
  let ν := μ.tilted (fun z => -W z)
  let F := centered μ f
  let H := centered μ h
  let J : X → ℝ := fun z => inner ℝ (F z) (H z)
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexp
  have hF : Bounded F (2 * M) := hf.centered μ
  have hH : Bounded H (2 * N) := hh.centered μ
  have hJ : Bounded J (2 * M * (2 * N)) := hF.inner hH
  have hρ' : Bounded (density μ W) (12 * b + 1) := by
    refine ⟨?_, fun z => ?_⟩
    · convert hρ.1.add (stronglyMeasurable_const (b := (1 : ℝ))) using 1
      ext z
      simp
    · simpa only [sub_add_cancel] using
        (norm_add_le (density μ W z - 1) (1 : ℝ)).trans (by simpa using hρ.2 z)
  have he : Bounded (fun z => density μ W z - w z) (20 * b ^ 2) :=
    ⟨hρ'.1.sub hw, fun z => herr z⟩
  have hw' : Bounded w (12 * b + 1 + 20 * b ^ 2) := by
    refine ⟨hw, fun z => ?_⟩
    calc
      ‖w z‖ = ‖density μ W z - (density μ W z - w z)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hρ'.2 z) (he.2 z))
  have hcov : spinContractedCovariance ν f h = spinContractedCovariance ν F H := by
    change (∫ z, inner ℝ (centered ν f z) (centered ν h z) ∂ν) =
      ∫ z, inner ℝ (centered ν F z) (centered ν H z) ∂ν
    have hF' : centered ν F = centered ν f := centered_sub_const ν (hf.integrable ν) _
    have hH' : centered ν H = centered ν h := centered_sub_const ν (hh.integrable ν) _
    rw [hF', hH']
  have hdiff : |(∫ z, J z ∂ν) - ∫ z, w z * J z ∂μ| ≤ 80 * M * N * b ^ 2 := by
    dsimp only [ν]
    rw [integral_tilted]
    change |(∫ z, density μ W z * J z ∂μ) - ∫ z, w z * J z ∂μ| ≤ _
    rw [← integral_sub ((hρ'.mul hJ).integrable μ) ((hw'.mul hJ).integrable μ)]
    simp_rw [← sub_mul]
    simpa only [Real.norm_eq_abs, show 20 * b ^ 2 * (2 * M * (2 * N)) =
      80 * M * N * b ^ 2 by ring] using integral_bound μ (he.mul hJ).2
  have hmeans : |inner ℝ (∫ z, F z ∂ν) (∫ z, H z ∂ν)| ≤ 576 * M * N * b ^ 2 := by
    calc
      _ ≤ ‖∫ z, F z ∂ν‖ * ‖∫ z, H z ∂ν‖ := abs_real_inner_le_norm _ _
      _ ≤ (12 * b * (2 * M)) * (12 * b * (2 * N)) :=
        mul_le_mul (tilted_centered_mean μ hf hρ) (tilted_centered_mean μ hh hρ)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hcov, covariance_eq ν hF hH]
  change |(∫ z, J z ∂ν) - inner ℝ (∫ z, F z ∂ν) (∫ z, H z ∂ν) -
    ∫ z, w z * J z ∂μ| ≤ _
  rw [sub_right_comm]
  exact (abs_sub _ _).trans (by linarith)

private lemma orders_four : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide

private lemma orders_three : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide

private def series (g : ℝ) (a : ℕ → E) : E :=
  ∑ m ∈ Finset.Icc 1 4, g ^ m • a m

private lemma series_bound {a : ℕ → E} {g K : ℝ} (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (ha : ∀ m ∈ Finset.Icc (1 : ℕ) 4, ‖a m‖ ≤ K) : ‖series g a‖ ≤ 4 * (g * K) := by
  unfold series
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => g * K)
    fun m hm => ?_).trans ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hg m)]
    have hp : g ^ m ≤ g := by
      simpa using pow_le_pow_of_le_one hg hg₁ (Finset.mem_Icc.mp hm).1
    exact mul_le_mul hp (ha m hm) (norm_nonneg _) hg
  · simp [orders_four]

private lemma centered_series (μ : Measure X) [IsProbabilityMeasure μ] [CompleteSpace E]
    {g K : ℝ} {f : X → E} {A : ℕ → X → E} (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hK : 0 ≤ K) (hf : StronglyMeasurable f)
    (hA : ∀ m ∈ Finset.Icc (1 : ℕ) 4, Bounded (A m) K)
    (hr : ∀ z, ‖f z - series g (fun m => A m z)‖ ≤ K * g ^ 5) :
    Bounded f (5 * K * g) ∧
    ∀ z, ‖centered μ f z - series g (fun m => centered μ (A m) z)‖ ≤ 2 * K * g ^ 5 := by
  let P := fun z => series g (fun m => A m z)
  let r := fun z => f z - P z
  have hP : Bounded P (4 * (g * K)) := by
    refine ⟨?_, fun z => series_bound hg hg₁ (fun m hm => (hA m hm).2 z)⟩
    convert (Finset.Icc (1 : ℕ) 4).stronglyMeasurable_sum
      (f := fun m => g ^ m • A m) (fun m hm => (hA m hm).1.const_smul _) using 1
    funext z
    simp [P, series, Finset.sum_apply]
  have hr' : Bounded r (K * g ^ 5) := ⟨hf.sub hP.1, hr⟩
  have hsum : ∀ z, f z = P z + r z := by
    intro z
    dsimp only [r]
    abel
  have hcent : ∀ z, centered μ f z = centered μ P z + centered μ r z := by
    have hi : (∫ z, f z ∂μ) = (∫ z, P z ∂μ) + ∫ z, r z ∂μ := by
      simp_rw [hsum]
      exact integral_add (hP.integrable μ) (hr'.integrable μ)
    intro z
    unfold centered
    rw [hi, hsum z]
    abel
  have hPc (z : X) : centered μ P z = series g (fun m => centered μ (A m) z) := by
    unfold centered P series
    dsimp only
    rw [integral_finsetSum _ (f := fun m x => g ^ m • A m x)
      (fun m hm => ((hA m hm).integrable μ).smul (g ^ m))]
    simp_rw [integral_smul, smul_sub, ← Finset.sum_sub_distrib]
  refine ⟨⟨hf, fun z => ?_⟩, fun z => ?_⟩
  · have hp : g ^ 5 ≤ g := by
      simpa using pow_le_pow_of_le_one hg hg₁ (show 1 ≤ 5 by decide)
    rw [hsum z]
    exact (norm_add_le _ _).trans ((add_le_add (hP.2 z) (hr z)).trans (by
      linarith [mul_le_mul_of_nonneg_left hp hK]))
  · rw [hcent z, ← hPc z, add_sub_cancel_left]
    simpa only [mul_assoc] using (hr'.centered μ).2 z

private lemma centered_orthogonal (μ : Measure X) [IsProbabilityMeasure μ] [CompleteSpace E]
    {f h : X → E} (hf : Integrable f μ) (hh : Integrable h μ)
    (horth : ∀ z y, inner ℝ (f z) (h y) = 0) (z : X) :
    inner ℝ (centered μ f z) (centered μ h z) = 0 := by
  have hzero (y : X) : inner ℝ (∫ x, f x ∂μ) (h y) = 0 := by
    rw [real_inner_comm (h y), ← integral_inner hf]
    simp_rw [real_inner_comm _ (h y), horth, integral_zero]
  have hzero' (x : E) (hx : ∀ y, inner ℝ x (h y) = 0) :
      inner ℝ x (∫ y, h y ∂μ) = 0 := by
    rw [← integral_inner hh]
    simp [hx]
  simp [centered, inner_sub_left, inner_sub_right, horth, hzero, hzero']

/-- The opposite-parity pairings vanish, leaving degrees two, four, six and eight. -/
private lemma polynomial_inner {a b : ℕ → E} {g K : ℝ}
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hK : 0 ≤ K)
    (ha : ∀ m ∈ Finset.Icc (1 : ℕ) 4, ‖a m‖ ≤ 2 * K)
    (hb : ∀ m ∈ Finset.Icc (1 : ℕ) 4, ‖b m‖ ≤ 2 * K)
    (horth : ∀ m k, m ∈ Finset.Icc (1 : ℕ) 4 → k ∈ Finset.Icc (1 : ℕ) 4 →
      Odd (m + k) → inner ℝ (a m) (b k) = 0) :
    |inner ℝ (series g a) (series g b) - g ^ 2 * inner ℝ (a 1) (b 1) -
      g ^ 4 * (∑ m ∈ Finset.Icc 1 3, inner ℝ (a m) (b (4 - m)))| ≤ 16 * K ^ 2 * g ^ 6 := by
  let j := fun m k => inner ℝ (a m) (b k)
  have hj (m k : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 4) (hk : k ∈ Finset.Icc (1 : ℕ) 4) :
      |j m k| ≤ 4 * K ^ 2 := by
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (ha m hm) (hb k hk) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hterm (n m k : ℕ) (hn : 6 ≤ n) (hm : m ∈ Finset.Icc (1 : ℕ) 4)
      (hk : k ∈ Finset.Icc (1 : ℕ) 4) : |g ^ n * j m k| ≤ 4 * K ^ 2 * g ^ 6 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hg _), mul_comm (4 * K ^ 2)]
    exact mul_le_mul (pow_le_pow_of_le_one hg hg₁ hn) (hj m k hm hk) (abs_nonneg _)
      (pow_nonneg hg _)
  have hpar (m k : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 4)
      (hk : k ∈ Finset.Icc (1 : ℕ) 4) (hn : Odd (m + k)) : j m k = 0 := horth m k hm hk hn
  have hexpand : inner ℝ (series g a) (series g b) - g ^ 2 * j 1 1 -
      g ^ 4 * (∑ m ∈ Finset.Icc 1 3, j m (4 - m)) =
      (g ^ 6 * j 2 4 + g ^ 6 * j 3 3) + (g ^ 6 * j 4 2 + g ^ 8 * j 4 4) := by
    simp [series, orders_four, orders_three, Finset.sum_insert, inner_add_left,
      inner_add_right, real_inner_smul_left, inner_smul_right, ← show
        ∀ m k, j m k = inner ℝ (a m) (b k) from fun _ _ => rfl,
      hpar 1 2 (by decide) (by decide) (by decide),
      hpar 1 4 (by decide) (by decide) (by decide),
      hpar 2 1 (by decide) (by decide) (by decide),
      hpar 2 3 (by decide) (by decide) (by decide),
      hpar 3 2 (by decide) (by decide) (by decide),
      hpar 3 4 (by decide) (by decide) (by decide),
      hpar 4 1 (by decide) (by decide) (by decide),
      hpar 4 3 (by decide) (by decide) (by decide)]
    ring
  change |inner ℝ (series g a) (series g b) - g ^ 2 * j 1 1 -
    g ^ 4 * (∑ m ∈ Finset.Icc 1 3, j m (4 - m))| ≤ _
  rw [hexpand]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith [hterm 6 2 4 (by decide) (by decide) (by decide),
    hterm 6 3 3 (by decide) (by decide) (by decide),
    hterm 6 4 2 (by decide) (by decide) (by decide),
    hterm 8 4 4 (by decide) (by decide) (by decide)]

private lemma weighted_pointwise {a b : ℕ → E} {F H : E} {g K u : ℝ}
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hK : 0 ≤ K)
    (ha : ∀ m ∈ Finset.Icc (1 : ℕ) 4, ‖a m‖ ≤ 2 * K)
    (hb : ∀ m ∈ Finset.Icc (1 : ℕ) 4, ‖b m‖ ≤ 2 * K)
    (horth : ∀ m k, m ∈ Finset.Icc (1 : ℕ) 4 → k ∈ Finset.Icc (1 : ℕ) 4 →
      Odd (m + k) → inner ℝ (a m) (b k) = 0)
    (hH : ‖H‖ ≤ 10 * K * g)
    (hFrem : ‖F - series g a‖ ≤ 2 * K * g ^ 5)
    (hHrem : ‖H - series g b‖ ≤ 2 * K * g ^ 5)
    (hu : |u| ≤ 2 * K) :
    let j := inner ℝ (a 1) (b 1)
    let q := ∑ m ∈ Finset.Icc 1 3, inner ℝ (a m) (b (4 - m))
    |(1 - g ^ 2 * u) * inner ℝ F H - g ^ 2 * j - g ^ 4 * (q - j * u)| ≤
      52 * K ^ 2 * g ^ 6 + 128 * K ^ 3 * g ^ 6 := by
  intro j q
  let J := inner ℝ F H
  let P := inner ℝ (series g a) (series g b)
  have hdiff : |J - P| ≤ 36 * K ^ 2 * g ^ 6 := by
    have hid : J - P =
        inner ℝ (F - series g a) H + inner ℝ (series g a) (H - series g b) := by
      simp only [J, P, inner_sub_left, inner_sub_right]
      ring
    have hfirst : |inner ℝ (F - series g a) H| ≤ (2 * K * g ^ 5) * (10 * K * g) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hFrem hH (norm_nonneg _) (by positivity))
    have hsecond : |inner ℝ (series g a) (H - series g b)| ≤
        (4 * (g * (2 * K))) * (2 * K * g ^ 5) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (series_bound hg hg₁ ha) hHrem (norm_nonneg _) (by positivity))
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))
  have hpoly : |J - g ^ 2 * j - g ^ 4 * q| ≤ 52 * K ^ 2 * g ^ 6 := by
    rw [show J - g ^ 2 * j - g ^ 4 * q = (J - P) + (P - g ^ 2 * j - g ^ 4 * q) by ring]
    exact (abs_add_le _ _).trans
      ((add_le_add hdiff (polynomial_inner hg hg₁ hK ha hb horth)).trans_eq (by ring))
  have hq : |q| ≤ 12 * K ^ 2 := by
    have ht : ∀ m ∈ Finset.Icc (1 : ℕ) 3, |inner ℝ (a m) (b (4 - m))| ≤ 4 * K ^ 2 := by
      intro m hm
      have hm' : m ∈ Finset.Icc (1 : ℕ) 4 := by
        obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
      have hn' : 4 - m ∈ Finset.Icc (1 : ℕ) 4 := by
        obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (ha m hm') (hb (4 - m) hn') (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans_eq (by
      simp [orders_three]
      ring))
  have hlead : |J - g ^ 2 * j| ≤ 64 * K ^ 2 * g ^ 4 := by
    have hp := pow_le_pow_of_le_one hg hg₁ (show 4 ≤ 6 by decide)
    have hq' : |g ^ 4 * q| ≤ g ^ 4 * (12 * K ^ 2) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hg _)]
      gcongr
    rw [show J - g ^ 2 * j = (J - g ^ 2 * j - g ^ 4 * q) + g ^ 4 * q by ring]
    exact (abs_add_le _ _).trans ((add_le_add hpoly hq').trans (calc
      _ ≤ 52 * K ^ 2 * g ^ 4 + g ^ 4 * (12 * K ^ 2) := by gcongr
      _ = _ := by ring))
  have hprod : |(g ^ 2 * u) * (J - g ^ 2 * j)| ≤ 128 * K ^ 3 * g ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hg _)]
    calc
      _ ≤ (g ^ 2 * (2 * K)) * (64 * K ^ 2 * g ^ 4) := by gcongr
      _ = _ := by ring
  change |(1 - g ^ 2 * u) * J - g ^ 2 * j - g ^ 4 * (q - j * u)| ≤ _
  rw [show (1 - g ^ 2 * u) * J - g ^ 2 * j - g ^ 4 * (q - j * u) =
    (J - g ^ 2 * j - g ^ 4 * q) - (g ^ 2 * u) * (J - g ^ 2 * j) by ring]
  exact (abs_sub _ _).trans (add_le_add hpoly hprod)

private theorem proof_aux : SpinCovarianceTilt.Stmt := by
  refine ⟨17000, by norm_num, ?_⟩
  intro X E _ _ _ _ μ _ g K f h e A B W U hg hg₁ hK hb hf hh hW hU hmeas hcoeff
    hpar hpotential hremainder
  let b := K * g ^ 2
  let ν := μ.tilted (fun z => -W z)
  let f₀ := fun z => f z - e
  let h₀ := fun z => h z - e
  let V := centered μ U
  let w := fun z => 1 - g ^ 2 * V z
  let J := fun z => inner ℝ (centered μ f₀ z) (centered μ h₀ z)
  let L := fun z => inner ℝ (centered μ (A 1) z) (centered μ (B 1) z)
  let Q := fun z => ∑ m ∈ Finset.Icc 1 3,
    inner ℝ (centered μ (A m) z) (centered μ (B (4 - m)) z)
  have hK₀ : 0 ≤ K := by linarith
  have hb₀ : 0 ≤ b := by
    dsimp [b]
    positivity
  have hWb : Bounded W b := ⟨hW.stronglyMeasurable, fun z => (hpotential z).1⟩
  have hUb : Bounded U K := ⟨hU.stronglyMeasurable, fun z => (hpotential z).2.1⟩
  have hV : Bounded V (2 * K) := hUb.centered μ
  have hpert : Bounded (fun z => W z - g ^ 2 * U z) (K * g ^ 4) :=
    ⟨(hW.sub (measurable_const.mul hU)).stronglyMeasurable, fun z => (hpotential z).2.2⟩
  obtain ⟨hexp, hρ, hρerr⟩ := density_bounds μ hb₀ hb hWb
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexp
  have hweight (z : X) : |density μ W z - w z| ≤ 20 * b ^ 2 := by
    have hcent : centered μ (fun x => W x - g ^ 2 * U x) z =
        centered μ W z - g ^ 2 * V z := by
      have hscaled : Integrable (fun x => g ^ 2 * U x) μ :=
        (hUb.integrable μ).smul (g ^ 2)
      simp only [V, centered]
      rw [integral_sub (hWb.integrable μ) hscaled, integral_const_mul]
      ring
    have ht : |centered μ (fun x => W x - g ^ 2 * U x) z| ≤ 2 * (K * g ^ 4) :=
      (hpert.centered μ).2 z
    have hsmall : K * g ^ 4 ≤ b ^ 2 := by
      calc
        K * g ^ 4 ≤ K ^ 2 * g ^ 4 := by
          gcongr
          nlinarith
        _ = b ^ 2 := by
          dsimp [b]
          ring
    have hid : density μ W z - w z = (density μ W z - 1 + centered μ W z) -
        centered μ (fun x => W x - g ^ 2 * U x) z := by
      rw [hcent]
      dsimp [w]
      ring
    rw [hid]
    exact (abs_sub _ _).trans ((add_le_add (hρerr.2 z) ht).trans (by linarith))
  have hw : Bounded w (1 + g ^ 2 * (2 * K)) := by
    refine ⟨stronglyMeasurable_const.sub (hV.1.const_mul _), fun z => ?_⟩
    calc
      |w z| ≤ |(1 : ℝ)| + |g ^ 2 * V z| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg g)]
        gcongr
        exact hV.2 z
  have hA (m : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 4) : Bounded (A m) K :=
    ⟨(hmeas m).1, fun z => by
      have hc := hcoeff m z (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      linarith [norm_nonneg (B m z)]⟩
  have hB (m : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 4) : Bounded (B m) K :=
    ⟨(hmeas m).2, fun z => by
      have hc := hcoeff m z (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      linarith [norm_nonneg (A m z)]⟩
  obtain ⟨hfb, hfr⟩ := centered_series μ hg.le hg₁ hK₀ (hf.sub stronglyMeasurable_const)
    hA (fun z => (hremainder z).1)
  obtain ⟨hhb, hhr⟩ := centered_series μ hg.le hg₁ hK₀ (hh.sub stronglyMeasurable_const)
    hB (fun z => (hremainder z).2)
  have hAc (m : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 4) := (hA m hm).centered μ
  have hBc (m : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 4) := (hB m hm).centered μ
  have hJ := (hfb.centered μ).inner (hhb.centered μ)
  have hL := (hAc 1 (by decide)).inner (hBc 1 (by decide))
  have hQterm (m : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 3) :
      Integrable (fun z => inner ℝ (centered μ (A m) z) (centered μ (B (4 - m)) z)) μ := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hm
    exact ((hAc m (Finset.mem_Icc.mpr ⟨hl, by omega⟩)).inner
      (hBc (4 - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).integrable μ
  have hQ : Integrable Q μ := integrable_finsetSum _ hQterm
  have hpoint (z : X) : |w z * J z - g ^ 2 * L z - g ^ 4 * (Q z - L z * V z)| ≤
      52 * K ^ 2 * g ^ 6 + 128 * K ^ 3 * g ^ 6 := by
    have horth (m k : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) 4)
        (hk : k ∈ Finset.Icc (1 : ℕ) 4) (ho : Odd (m + k)) :
        inner ℝ (centered μ (A m) z) (centered μ (B k) z) = 0 :=
      centered_orthogonal μ ((hA m hm).integrable μ) ((hB k hk).integrable μ)
        (fun x y => hpar m k x y ho) z
    exact weighted_pointwise hg.le hg₁ hK₀ (fun m hm => (hAc m hm).2 z)
      (fun m hm => (hBc m hm).2 z) horth (by
        have hz : ‖centered μ h₀ z‖ ≤ 2 * (5 * K * g) := (hhb.centered μ).2 z
        linarith)
      (hfr z) (hhr z) (hV.2 z)
  have hi : |(∫ z, w z * J z ∂μ) - g ^ 2 * (∫ z, L z ∂μ) -
      g ^ 4 * ∫ z, (Q z - L z * V z) ∂μ| ≤ 52 * K ^ 2 * g ^ 6 + 128 * K ^ 3 * g ^ 6 := by
    have h₁ : Integrable (fun z => w z * J z) μ := (hw.mul hJ).integrable μ
    have h₂ : Integrable (fun z => g ^ 2 * L z) μ := (hL.integrable μ).smul (g ^ 2)
    have h₃ : Integrable (fun z => L z * V z) μ := (hL.mul hV).integrable μ
    have h₄ : Integrable (fun z => g ^ 4 * (Q z - L z * V z)) μ :=
      (hQ.sub h₃).smul (g ^ 4)
    have h₁₂ : Integrable (fun z => w z * J z - g ^ 2 * L z) μ := h₁.sub h₂
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h₁ h₂,
      ← integral_sub h₁₂ h₄]
    rw [← Real.norm_eq_abs]
    apply integral_bound μ
    intro z
    simpa only [Real.norm_eq_abs] using hpoint z
  have htilt := tilted_covariance_error μ hexp hfb hhb hb₀ (by positivity)
    hρ hw.1 hweight
  have hshift : spinContractedCovariance ν f₀ h₀ = spinContractedCovariance ν f h := by
    have hfi : Integrable f ν := by
      convert (hfb.integrable ν).add (integrable_const e) using 1
      funext z
      simp
    have hhi : Integrable h ν := by
      convert (hhb.integrable ν).add (integrable_const e) using 1
      funext z
      simp
    have hf' : centered ν f₀ = centered ν f := centered_sub_const ν hfi e
    have hh' : centered ν h₀ = centered ν h := centered_sub_const ν hhi e
    change (∫ z, inner ℝ (centered ν f₀ z) (centered ν h₀ z) ∂ν) =
      ∫ z, inner ℝ (centered ν f z) (centered ν h z) ∂ν
    rw [hf', hh']
  have hcorr : (∫ z, Q z - L z * V z ∂μ) =
      (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (B (4 - m))) -
      spinContractedTriple μ (A 1) (B 1) U := by
    rw [integral_sub hQ ((hL.mul hV).integrable μ)]
    unfold Q
    rw [integral_finsetSum _ hQterm]
    rfl
  change |spinContractedCovariance ν f h - g ^ 2 * (∫ z, L z ∂μ) -
    g ^ 4 * _| ≤ _
  rw [← hshift, ← hcorr]
  have hsplit : spinContractedCovariance ν f₀ h₀ - g ^ 2 * (∫ z, L z ∂μ) -
      g ^ 4 * (∫ z, Q z - L z * V z ∂μ) =
      (spinContractedCovariance ν f₀ h₀ - ∫ z, w z * J z ∂μ) +
      ((∫ z, w z * J z ∂μ) - g ^ 2 * (∫ z, L z ∂μ) -
        g ^ 4 * (∫ z, Q z - L z * V z ∂μ)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add htilt hi).trans ?_)
  have hk₂ : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK (by decide)
  have hk₃ : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hK (by decide)
  have hk₄ : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK (by decide)
  calc
    _ = (16400 * K ^ 4 + 52 * K ^ 2 + 128 * K ^ 3) * g ^ 6 := by dsimp [b]; ring
    _ ≤ (16400 * K ^ 6 + 52 * K ^ 6 + 128 * K ^ 6) * g ^ 6 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hK₀ 6) (pow_nonneg hg.le 6)]

end SpinCovarianceTilt

/-- The second-order expansion in the tilt for the contracted spin covariance. -/
theorem SpinCovarianceTilt.proof : SpinCovarianceTilt.Stmt := SpinCovarianceTilt.proof_aux

end

end SigmaModel
