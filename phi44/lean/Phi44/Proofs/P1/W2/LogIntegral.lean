module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The logarithmically weighted integral of paper lines 3391–3393. -/

public noncomputable section

open MeasureTheory Set

namespace Phi44.Proofs.W2

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private theorem integrableEnvelope {t : ℝ} (ht : 2 < t) :
    Integrable (fun q : E4 => (1 + ‖q‖) ^ (-t) * ‖q‖⁻¹ ^ 2) := by
  let f (r : ℝ) := (1 + r) ^ (-t) * r⁻¹ ^ 2
  apply (integrable_fun_norm_addHaar (volume : Measure E4) (f := f)).mpr
  have hd : Module.finrank ℝ E4 - 1 = 3 := by simp
  simp only [hd, smul_eq_mul]
  have he (r : ℝ) (hr : 0 < r) : r ^ (3 : ℕ) * f r = r * (1 + r) ^ (-t) := by
    dsimp only [f]
    field_simp
  have hm : Measurable (fun r : ℝ => r ^ (3 : ℕ) * f r) := by dsimp only [f]; fun_prop
  have hpart : Ioo (0 : ℝ) 1 ∪ Ioi 1 ∪ {1} = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Ioi, mem_singleton_iff]
    constructor
    · rintro ((⟨h, _⟩ | h) | rfl) <;> linarith
    · intro h
      rcases lt_trichotomy x 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inr hgt)
  rw [← hpart, integrableOn_union, integrableOn_union]
  refine ⟨⟨?_, ?_⟩, integrableOn_singleton (hx := by simp)⟩
  · apply (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
      hm.aestronglyMeasurable
    have hae : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), r ∈ Ioo (0 : ℝ) 1 :=
      self_mem_ae_restrict measurableSet_Ioo
    filter_upwards [hae] with r hr
    have hr₀ : 0 < r := hr.1
    rw [he r hr₀, Real.norm_of_nonneg (by positivity)]
    have hp : (1 + r) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hr.1]) (by linarith)
    exact (mul_le_of_le_one_right hr.1.le hp).trans hr.2.le
  · apply (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - t < -1) zero_lt_one).mono'
      hm.aestronglyMeasurable
    have hae : ∀ᵐ r ∂volume.restrict (Ioi (1 : ℝ)), r ∈ Ioi (1 : ℝ) :=
      self_mem_ae_restrict measurableSet_Ioi
    filter_upwards [hae] with r hr
    have hr₀ : 0 < r := zero_lt_one.trans hr
    rw [he r hr₀, Real.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.rpow_add hr₀, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr₀ (by linarith) (by linarith)) hr₀.le

private theorem logWeight_le {δ g R r : ℝ} (hδ : 0 < δ) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 1 ≤ R) (hr : 0 < r) :
    ((g⁻¹ + Real.log (2 + R / r))⁻¹) ^ 2 ≤
      ((g⁻¹ + Real.log R)⁻¹) ^ 2 * ((1 + δ⁻¹) ^ 2 * (1 + r) ^ (2 * δ)) := by
  let A := g⁻¹ + Real.log R
  let B := g⁻¹ + Real.log (2 + R / r)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have harg : 1 ≤ 2 + R / r := by linarith [div_nonneg hR₀.le hr.le]
  have hB : 0 < B := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Real.log_nonneg harg)
  have hBg : 1 ≤ B := ((one_le_inv₀ hg).mpr hg').trans
    (le_add_of_nonneg_right (Real.log_nonneg harg))
  have hA : 0 < A := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Real.log_nonneg hR)
  have hlog : Real.log R ≤ Real.log (2 + R / r) + Real.log (1 + r) := by
    rw [← Real.log_mul (ne_of_gt (zero_lt_one.trans_le harg)) (by positivity)]
    apply Real.log_le_log hR₀
    have he : (2 + R / r) * (1 + r) = 2 + R / r + 2 * r + R := by field_simp; ring
    rw [he]
    linarith [div_nonneg hR₀.le hr.le]
  have hlogPow : Real.log (1 + r) ≤ δ⁻¹ * (1 + r) ^ δ := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + r) δ)
    rw [Real.log_rpow (by positivity : 0 < 1 + r)] at h
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have hpow : 1 ≤ (1 + r) ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hcomp : A ≤ B * ((1 + δ⁻¹) * (1 + r) ^ δ) := by
    have hlog₀ : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
    calc
      A ≤ B + Real.log (1 + r) := by dsimp only [A, B]; linarith
      _ ≤ B + B * Real.log (1 + r) := by
        gcongr
        exact le_mul_of_one_le_left hlog₀ hBg
      _ = B * (1 + Real.log (1 + r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hlogPow, hpow]) hB.le
  have hi : B⁻¹ ≤ A⁻¹ * ((1 + δ⁻¹) * (1 + r) ^ δ) := by
    rw [inv_eq_one_div, inv_mul_eq_div, div_le_div_iff₀ hB hA]
    simpa only [one_mul, mul_comm B] using hcomp
  have h := pow_le_pow_left₀ (inv_nonneg.mpr hB.le) hi 2
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity), mul_comm δ (↑(2 : ℕ) : ℝ)] at h
  exact h

/-- The nonnegative integrand in paper line 3391 is integrable and its
integral has the required uniform logarithmic bound. -/
theorem logarithmicRadialBound {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ g R : ℝ, 0 < g → g ≤ 1 → 1 ≤ R →
      let F := fun q : EuclideanSpace ℝ (Fin 4) => (1 + ‖q‖) ^ (-2 * s) * ‖q‖⁻¹ ^ 2 *
        ((g⁻¹ + Real.log (2 + R / ‖q‖))⁻¹) ^ 2
      Integrable F ∧ (∫ q, F q) ≤ C * ((g⁻¹ + Real.log R)⁻¹) ^ 2 := by
  let δ := (s - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let A (q : E4) := (1 + ‖q‖) ^ (-(s + 1)) * ‖q‖⁻¹ ^ 2
  let D := (1 + δ⁻¹) ^ 2
  have hA (q : E4) : 0 ≤ A q := by dsimp [A]; positivity
  have hD : 0 ≤ D := sq_nonneg _
  let C₀ := ∫ q, A q
  have hC₀ : 0 ≤ C₀ := integral_nonneg hA
  have hAi : Integrable A := integrableEnvelope (by linarith)
  refine ⟨D * C₀ + 1, by positivity, fun g R hg hg' hR => ?_⟩
  dsimp only
  let F (q : E4) := (1 + ‖q‖) ^ (-2 * s) * ‖q‖⁻¹ ^ 2 * ((g⁻¹ + Real.log (2 + R / ‖q‖))⁻¹) ^ 2
  let B := ((g⁻¹ + Real.log R)⁻¹) ^ 2
  have hf₀ (q : E4) : 0 ≤ F q := by unfold F; positivity
  have hle (q : E4) : F q ≤ (D * B) * A q := by
    by_cases h : q = 0
    · subst q
      simp [F, A]
    have hq : 0 < ‖q‖ := norm_pos_iff.mpr h
    unfold F
    calc
      _ ≤ (1 + ‖q‖) ^ (-2 * s) * ‖q‖⁻¹ ^ 2 * (B * (D * (1 + ‖q‖) ^ (2 * δ))) :=
        mul_le_mul_of_nonneg_left (logWeight_le hδ hg hg' hR hq) (by positivity)
      _ = (D * B) * A q := by
        calc
          _ = (D * B) * (((1 + ‖q‖) ^ (-2 * s) * (1 + ‖q‖) ^ (2 * δ)) * ‖q‖⁻¹ ^ 2) := by ring
          _ = _ := by
            rw [← Real.rpow_add (by positivity), show -2 * s + 2 * δ = -(s + 1) by dsimp only [δ]; ring]
  have hm : Measurable F := by unfold F; fun_prop
  have hi := hAi.const_mul (D * B)
  have hf : Integrable F := hi.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (hf₀ q)]
      exact hle q)
  refine ⟨hf, ?_⟩
  calc
    ∫ q, F q ≤ ∫ q, (D * B) * A q := integral_mono hf hi hle
    _ = D * C₀ * B := by rw [integral_const_mul]; change D * B * C₀ = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end Phi44.Proofs.W2
