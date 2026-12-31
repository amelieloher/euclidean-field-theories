module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The radial integral estimate of paper line 3403. -/

public noncomputable section

open MeasureTheory Set

namespace Phi44.Proofs.W2

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The factor `|q|⁻²ˢ min{R⁻², |q|⁻²}` majorizing the last integral of Step 3. -/
@[expose] def radialMajorant (s R r : ℝ) : ℝ :=
  r ^ (-2 * s) * min (R⁻¹ ^ 2) (r⁻¹ ^ 2)

private theorem radialMajorant_nonneg (s R : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialMajorant s R r := by
  unfold radialMajorant
  positivity

private theorem radialMajorant_integrable_one {s : ℝ} (hs₁ : 1 < s) (hs₂ : s < 2) :
    Integrable (fun q : E4 => radialMajorant s 1 ‖q‖) := by
  apply (integrable_fun_norm_addHaar (volume : Measure E4) (f := radialMajorant s 1)).mpr
  have hd : Module.finrank ℝ E4 - 1 = 3 := by simp
  simp only [hd, smul_eq_mul]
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
  · have hi : IntegrableOn (fun r : ℝ => r ^ (3 - 2 * s)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    apply hi.congr_fun _ measurableSet_Ioo
    intro r hr
    have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr.1).2 hr.2.le
    have hsquare : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ hinv
    change r ^ (3 - 2 * s) = r ^ (3 : ℕ) * radialMajorant s 1 r
    rw [radialMajorant, inv_one, one_pow, min_eq_left hsquare, mul_one,
      ← Real.rpow_natCast, ← Real.rpow_add hr.1]
    norm_num
    ring_nf
  · have hi : IntegrableOn (fun r : ℝ => r ^ (1 - 2 * s)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    apply hi.congr_fun _ measurableSet_Ioi
    intro r hr
    have hr₀ : 0 < r := zero_lt_one.trans hr
    have hinv : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).2 hr.le
    have hsquare : r⁻¹ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hr₀.le) hinv 2
    change r ^ (1 - 2 * s) = r ^ (3 : ℕ) * radialMajorant s 1 r
    rw [radialMajorant, inv_one, one_pow, min_eq_right hsquare, ← mul_assoc,
      ← Real.rpow_natCast r 3, ← Real.rpow_add hr₀, inv_pow, ← Real.rpow_natCast r 2,
      ← Real.rpow_neg hr₀.le, ← Real.rpow_add hr₀]
    norm_num
    ring_nf

private theorem radialMajorant_scale (s : ℝ) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) :
    radialMajorant s R r = R ^ (-2 * s - 2) * radialMajorant s 1 (R⁻¹ * r) := by
  have he : R ^ (-2 * s - 2) * (R⁻¹ ^ (-2 * s) : ℝ) = R⁻¹ ^ 2 := by
    rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_add hR,
      show -2 * s - 2 + -(-2 * s) = -2 by ring, Real.rpow_neg hR.le,
      Real.rpow_ofNat, inv_pow]
  have hm : min (R⁻¹ ^ 2) (r⁻¹ ^ 2) = R⁻¹ ^ 2 * min (1 : ℝ) ((R⁻¹ * r)⁻¹ ^ 2) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg _), mul_one, mul_inv, inv_inv, mul_pow,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow, one_mul]
  rw [radialMajorant, radialMajorant, inv_one, one_pow, hm,
    Real.mul_rpow (inv_nonneg.mpr hR.le) hr]
  rw [← he]
  ring

/-- The continuum comparison integral is integrable and bounded by a constant
depending on `s` times `R^(2-2s)`. -/
theorem continuumRadialBound {s : ℝ} (hs₁ : 1 < s) (hs₂ : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      Integrable (fun q : EuclideanSpace ℝ (Fin 4) => (1 + ‖q‖) ^ (-2 * s) * min (R⁻¹ ^ 2) (‖q‖⁻¹ ^ 2)) ∧
      (∫ q : EuclideanSpace ℝ (Fin 4), (1 + ‖q‖) ^ (-2 * s) * min (R⁻¹ ^ 2) (‖q‖⁻¹ ^ 2)) ≤
        C * R ^ (2 - 2 * s) := by
  let C₀ := ∫ q : E4, radialMajorant s 1 ‖q‖
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => radialMajorant_nonneg s 1 (norm_nonneg _)
  refine ⟨C₀ + 1, by linarith, fun R hR => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have he (q : E4) : radialMajorant s R ‖q‖ =
      R ^ (-2 * s - 2) * radialMajorant s 1 ‖R⁻¹ • q‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le),
      radialMajorant_scale s hR₀ (norm_nonneg q)]
  have hi := ((radialMajorant_integrable_one hs₁ hs₂).comp_smul (inv_ne_zero hR₀.ne')).const_mul
    (R ^ (-2 * s - 2))
  have hI : Integrable (fun q : E4 => radialMajorant s R ‖q‖) :=
    hi.congr (Filter.Eventually.of_forall fun q => (he q).symm)
  let f : E4 → ℝ := fun q => (1 + ‖q‖) ^ (-2 * s) * min (R⁻¹ ^ 2) (‖q‖⁻¹ ^ 2)
  have hf₀ (q : E4) : 0 ≤ f q := by dsimp [f]; positivity
  have hle (q : E4) : f q ≤ radialMajorant s R ‖q‖ := by
    by_cases h : q = 0
    · subst q
      simp only [f, radialMajorant, norm_zero, inv_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        min_eq_right (sq_nonneg (R⁻¹)), mul_zero, le_refl]
    unfold radialMajorant f
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr h) (by linarith) (by linarith)) (by positivity)
  have hfm : Measurable f := by unfold f; fun_prop
  have hf : Integrable f := hI.mono' hfm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (hf₀ q)]
      exact hle q)
  refine ⟨hf, ?_⟩
  calc
    ∫ q, f q ≤ ∫ q : E4, radialMajorant s R ‖q‖ := integral_mono hf hI hle
    _ = C₀ * R ^ (2 - 2 * s) := by
      simp_rw [he]
      rw [integral_const_mul, Measure.integral_comp_inv_smul volume
        (fun q : E4 => radialMajorant s 1 ‖q‖) R, show Module.finrank ℝ E4 = 4 by simp,
        abs_of_nonneg (pow_nonneg hR₀.le _), smul_eq_mul, ← mul_assoc,
        ← Real.rpow_natCast R 4, ← Real.rpow_add hR₀]
      have h : -2 * s - 2 + 4 = 2 - 2 * s := by ring
      norm_num only [Nat.cast_ofNat] at *
      rw [h, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (show C₀ ≤ C₀ + 1 by linarith) (by positivity)

end Phi44.Proofs.W2
