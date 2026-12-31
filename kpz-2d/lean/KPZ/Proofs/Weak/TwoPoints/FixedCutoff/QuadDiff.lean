module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Taylor

/-!
# Paper 1, Remark 6.7, step 1: comparing quadratic terms

The quadratic term `quad(h) = (g(y) + g(z))²/2 - ∫ g² dm` is homogeneous of degree two, and
`|quad(h₁) - quad(h₂)| ≤ 12 D (S₁ + S₂)` if `|h₁ - h₂| ≤ D`, `|h₁| ≤ S₁`, `|h₂| ≤ S₂`. With the
Taylor bound this gives, for `|V - s L| ≤ D`, `|L| ≤ a` and `|V| ≤ S`,
`|∫ f tilt(V) - ∫ f - ∫ f lin(V) - s² ∫ f quad(L)| ≤ 300 S³ + 12 D (S + s a)`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

theorem quadTerm_smul (h : α → ℝ) (c : ℝ) (p : α × α) :
    quadTerm m (fun x => c * h x) p = c ^ 2 * quadTerm m h p := by
  have hpm : pmean m (fun x => c * h x) = c * pmean m h := integral_const_mul _ _
  have hc (x : α) : centred m (fun x => c * h x) x = c * centred m h x := by
    simp only [centred, hpm]; ring
  have hsq : sqMean m (fun x => c * h x) = c ^ 2 * sqMean m h := by
    simp only [sqMean, hc, mul_pow]
    exact integral_const_mul _ _
  simp only [quadTerm, linTerm, hc, hsq]
  ring

theorem measurable_quadTerm {h : α → ℝ} (hm : Measurable h) : Measurable (quadTerm m h) :=
  (((measurable_linTerm hm).pow_const 2).div_const 2).sub_const _

variable [IsProbabilityMeasure m]

theorem abs_quadTerm_sub_le {h₁ h₂ : α → ℝ} (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    {S₁ S₂ D : ℝ} (hb₁ : ∀ x, |h₁ x| ≤ S₁) (hb₂ : ∀ x, |h₂ x| ≤ S₂)
    (hD : ∀ x, |h₁ x - h₂ x| ≤ D) (p : α × α) :
    |quadTerm m h₁ p - quadTerm m h₂ p| ≤ 12 * D * (S₁ + S₂) := by
  have hi₁ : Integrable h₁ m := integrable_of_abs_le hm₁ hb₁
  have hi₂ : Integrable h₂ m := integrable_of_abs_le hm₂ hb₂
  have hpm : |pmean m h₁ - pmean m h₂| ≤ D := by
    rw [pmean, pmean, ← integral_sub hi₁ hi₂]
    exact abs_integral_le_of_abs_le hD
  have hcd (x : α) : |centred m h₁ x - centred m h₂ x| ≤ 2 * D := by
    have : centred m h₁ x - centred m h₂ x = (h₁ x - h₂ x) - (pmean m h₁ - pmean m h₂) := by
      simp only [centred]; ring
    rw [this]
    linarith [abs_sub (h₁ x - h₂ x) (pmean m h₁ - pmean m h₂), hD x]
  have hcs (x : α) : |centred m h₁ x + centred m h₂ x| ≤ 2 * (S₁ + S₂) := by
    have := abs_add_le (centred m h₁ x) (centred m h₂ x)
    linarith [abs_centred_le (m := m) hb₁ x, abs_centred_le (m := m) hb₂ x]
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD p.1)
  have hS0 : 0 ≤ S₁ + S₂ := add_nonneg ((abs_nonneg _).trans (hb₁ p.1))
    ((abs_nonneg _).trans (hb₂ p.1))
  -- the linear terms
  have hld : |linTerm m h₁ p - linTerm m h₂ p| ≤ 4 * D := by
    have : linTerm m h₁ p - linTerm m h₂ p = (centred m h₁ p.1 - centred m h₂ p.1) +
        (centred m h₁ p.2 - centred m h₂ p.2) := by simp only [linTerm]; ring
    rw [this]
    linarith [abs_add_le (centred m h₁ p.1 - centred m h₂ p.1)
      (centred m h₁ p.2 - centred m h₂ p.2), hcd p.1, hcd p.2]
  have hls : |linTerm m h₁ p + linTerm m h₂ p| ≤ 4 * (S₁ + S₂) := by
    have : linTerm m h₁ p + linTerm m h₂ p = (centred m h₁ p.1 + centred m h₂ p.1) +
        (centred m h₁ p.2 + centred m h₂ p.2) := by simp only [linTerm]; ring
    rw [this]
    linarith [abs_add_le (centred m h₁ p.1 + centred m h₂ p.1)
      (centred m h₁ p.2 + centred m h₂ p.2), hcs p.1, hcs p.2]
  have hlin : |linTerm m h₁ p ^ 2 / 2 - linTerm m h₂ p ^ 2 / 2| ≤ 8 * D * (S₁ + S₂) := by
    have : linTerm m h₁ p ^ 2 / 2 - linTerm m h₂ p ^ 2 / 2 =
        (linTerm m h₁ p - linTerm m h₂ p) * (linTerm m h₁ p + linTerm m h₂ p) / 2 := by ring
    rw [this, abs_div, abs_mul, abs_two]
    have := mul_le_mul hld hls (abs_nonneg _) (by positivity)
    linarith
  -- the second moments
  have hsq (x : α) : |centred m h₁ x ^ 2 - centred m h₂ x ^ 2| ≤ 4 * D * (S₁ + S₂) := by
    have : centred m h₁ x ^ 2 - centred m h₂ x ^ 2 =
        (centred m h₁ x - centred m h₂ x) * (centred m h₁ x + centred m h₂ x) := by ring
    rw [this, abs_mul]
    have := mul_le_mul (hcd x) (hcs x) (abs_nonneg _) (by positivity)
    linarith
  have hsm : |sqMean m h₁ - sqMean m h₂| ≤ 4 * D * (S₁ + S₂) := by
    have hc₁ : Integrable (fun x => centred m h₁ x ^ 2) m :=
      integrable_of_abs_le ((measurable_centred hm₁).pow_const 2) (C := (2 * S₁) ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_centred_le hb₁ x) 2
    have hc₂ : Integrable (fun x => centred m h₂ x ^ 2) m :=
      integrable_of_abs_le ((measurable_centred hm₂).pow_const 2) (C := (2 * S₂) ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_centred_le hb₂ x) 2
    rw [sqMean, sqMean, ← integral_sub hc₁ hc₂]
    exact abs_integral_le_of_abs_le hsq
  have : quadTerm m h₁ p - quadTerm m h₂ p =
      (linTerm m h₁ p ^ 2 / 2 - linTerm m h₂ p ^ 2 / 2) - (sqMean m h₁ - sqMean m h₂) := by
    simp only [quadTerm]; ring
  rw [this]
  linarith [abs_sub (linTerm m h₁ p ^ 2 / 2 - linTerm m h₂ p ^ 2 / 2)
    (sqMean m h₁ - sqMean m h₂)]

/-- **The pointwise bound of the expansion.** For `|V - s L| ≤ D`, `|L| ≤ a`, `|V| ≤ S` and a test
`|f| ≤ 1`: `|∫ f tilt(V) - ∫ f - ∫ f lin(V) - s² ∫ f quad(L)| ≤ 300 S³ + 12 D (S + s a)`. -/
theorem abs_expansion_le {V L : α → ℝ} (hV : Measurable V) (hL : Measurable L) {s a D S : ℝ}
    (hs : 0 ≤ s) (hLa : ∀ x, |L x| ≤ a) (hVS : ∀ x, |V x| ≤ S) (hD : ∀ x, |V x - s * L x| ≤ D)
    {f : α × α → ℝ} (hf : Measurable f) (hf1 : ∀ p, |f p| ≤ 1) :
    |(∫ p, f p * tilt m V p ∂(m.prod m)) - (∫ p, f p ∂(m.prod m)) -
        (∫ p, f p * linTerm m V p ∂(m.prod m)) -
        s ^ 2 * (∫ p, f p * quadTerm m L p ∂(m.prod m))| ≤
      300 * S ^ 3 + 12 * D * (S + s * a) := by
  have hT := abs_integral_tilt_sub_le (m := m) hV hVS hf hf1
  have hsL : Measurable fun x => s * L x := hL.const_mul s
  have hbsL (x : α) : |s * L x| ≤ s * a := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left (hLa x) hs
  have hq := abs_quadTerm_sub_le (m := m) hV hsL hVS hbsL hD
  have hqi : |∫ p, f p * quadTerm m V p ∂(m.prod m) -
      s ^ 2 * ∫ p, f p * quadTerm m L p ∂(m.prod m)| ≤ 12 * D * (S + s * a) := by
    have hq1 : Integrable (fun p => f p * quadTerm m V p) (m.prod m) :=
      integrable_of_abs_le (hf.mul (measurable_quadTerm hV)) (C := 12 * S ^ 2) fun p => by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 p)).trans (abs_quadTerm_le hVS p)
    have hq2 : Integrable (fun p => f p * quadTerm m (fun x => s * L x) p) (m.prod m) :=
      integrable_of_abs_le (hf.mul (measurable_quadTerm hsL)) (C := 12 * (s * a) ^ 2)
        fun p => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 p)).trans (abs_quadTerm_le hbsL p)
    have he : s ^ 2 * ∫ p, f p * quadTerm m L p ∂(m.prod m) =
        ∫ p, f p * quadTerm m (fun x => s * L x) p ∂(m.prod m) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show s ^ 2 * (f p * quadTerm m L p) = f p * quadTerm m (fun x => s * L x) p
      rw [quadTerm_smul]; ring
    rw [he, ← integral_sub hq1 hq2]
    refine abs_integral_le_of_abs_le fun p => ?_
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 p)).trans (hq p)
  calc _ = |((∫ p, f p * tilt m V p ∂(m.prod m)) - (∫ p, f p ∂(m.prod m)) -
          (∫ p, f p * linTerm m V p ∂(m.prod m)) - (∫ p, f p * quadTerm m V p ∂(m.prod m))) +
          ((∫ p, f p * quadTerm m V p ∂(m.prod m)) -
            s ^ 2 * ∫ p, f p * quadTerm m L p ∂(m.prod m))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hT hqi)

end KPZ.Weak.TwoPoints.FixedCutoff
