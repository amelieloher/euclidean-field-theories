module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Scalar Gaussian estimates for path functional moments

An exponential of a centered Gaussian minus a deterministic shift has an exact
seminorm formula. The seminorm of the Gaussian itself scales with its standard
deviation. Together with Hölder these control exponential increments.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZ.Foundations.Adapted

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem measurable_eval (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) :
    Measurable (ξ h) :=
  hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

public theorem eLpNorm_exp_eval_sub (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l)
    {p : ℝ} (hp : 0 < p) (a : ℝ) :
    eLpNorm (fun ω => Real.exp (ξ h ω - a)) (ENNReal.ofReal p) P =
      ENNReal.ofReal (Real.exp (p * ‖h‖ ^ 2 / 2 - a)) := by
  have hm := (measurable_eval hξ h).sub_const a |>.exp
  have hi : Integrable (fun ω => Real.exp (p * ξ h ω)) P :=
    (hξ.hasLaw_eval h).integrable_comp (integrable_exp_mul_gaussianReal p)
  have he (ω : Ω) : ‖Real.exp (ξ h ω - a)‖ ^ p =
      Real.exp (-(p * a)) * Real.exp (p * ξ h ω) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hInt : (∫ ω, ‖Real.exp (ξ h ω - a)‖ ^ p ∂P) =
      Real.exp (p ^ 2 * ‖h‖ ^ 2 / 2 - p * a) := by
    simp_rw [he]
    rw [integral_const_mul, ← mgf, mgf_gaussianReal (hξ.hasLaw_eval h) p,
      Real.coe_toNNReal _ (sq_nonneg _), zero_mul, zero_add, ← Real.exp_add]
    congr 1
    ring
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hmem : MemLp (fun ω => Real.exp (ξ h ω - a)) (ENNReal.ofReal p) P := by
    rw [memLp_iff]
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    have he' (ω : Ω) : ‖Real.exp (ξ h ω - a)‖ₑ ^ p =
        ‖Real.exp (-(p * a)) * Real.exp (p * ξ h ω)‖ₑ := by
      rw [← ofReal_norm (Real.exp (ξ h ω - a)),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, he, Real.enorm_eq_ofReal (by positivity)]
    simp_rw [he']
    exact (hi.const_mul _).hasFiniteIntegral
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, hInt, ← Real.exp_mul]
  congr 2
  field_simp

public theorem eLpNorm_eval (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) (q : ℝ≥0∞) :
    eLpNorm (ξ h) q P =
      ENNReal.ofReal ‖h‖ * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
  have hlaw : HasLaw (fun x : ℝ => ‖h‖ * x) (gaussianReal 0 (‖h‖ ^ 2).toNNReal)
      (gaussianReal 0 1) := by
    refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  calc
    eLpNorm (ξ h) q P = eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 (‖h‖ ^ 2).toNNReal) := by
      have hmap := eLpNorm_map_measure (g := id) (p := q) continuous_id.aestronglyMeasurable
        (hξ.hasLaw_eval h).aemeasurable
      rw [(hξ.hasLaw_eval h).map_eq] at hmap
      exact hmap.symm
    _ = eLpNorm (fun x : ℝ => ‖h‖ * x) q (gaussianReal 0 1) :=
      by
        have hmap := eLpNorm_map_measure (g := id) (p := q) continuous_id.aestronglyMeasurable
          hlaw.aemeasurable
        rw [hlaw.map_eq] at hmap
        exact hmap
    _ = _ := by
      change eLpNorm (‖h‖ • (id : ℝ → ℝ)) q _ = _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg h)]

public theorem ae_eval_sub (hξ : IsWhiteNoise l ξ P) (h k : NoiseSpace l) :
    (fun ω => ξ h ω - ξ k ω) =ᵐ[P] ξ (h - k) := by
  have hs := hξ.ae_eval_smul_add 1 (h - k) k
  rw [one_smul, sub_add_cancel] at hs
  filter_upwards [hs] with ω hω
  rw [hω, one_mul, add_sub_cancel_right]

private theorem exp_sub_bound (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  suffices h : ∀ x y : ℝ, y ≤ x →
      Real.exp x - Real.exp y ≤ (x - y) * (Real.exp x + Real.exp y) by
    rcases le_total b a with hab | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h a b hab
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonpos (sub_nonpos.mpr hab),
        neg_sub, neg_sub, add_comm (Real.exp a)]
      exact h b a hab
  intro x y hxy
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
  rw [← Real.exp_add] at h
  have hsum : x + (y - x) = y := by ring
  rw [hsum] at h
  have he : Real.exp x - Real.exp y ≤ (x - y) * Real.exp x := by linarith
  exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos y).le)
    (sub_nonneg.mpr hxy))

public theorem eLpNorm_exp_sub_exp_le {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {p q : ℝ≥0∞} [ENNReal.HolderTriple q q p] (hq : 1 ≤ q) :
    eLpNorm (fun ω => Real.exp (f ω) - Real.exp (g ω)) p P ≤
      eLpNorm (f - g) q P *
        (eLpNorm (Real.exp ∘ f) q P + eLpNorm (Real.exp ∘ g) q P) := by
  have h₁ := (hf.sub hg).aestronglyMeasurable (μ := P)
  have h₂ := (hf.exp.add hg.exp).aestronglyMeasurable (μ := P)
  calc
    _ ≤ eLpNorm ((f - g) • ((Real.exp ∘ f) + (Real.exp ∘ g))) p P := by
      apply eLpNorm_mono (hf.exp.sub hg.exp).aestronglyMeasurable
        (fun ω => ?_)
      simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
        Pi.mul_apply, Function.comp_apply, abs_mul, abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
        using exp_sub_bound (f ω) (g ω)
    _ ≤ eLpNorm (f - g) q P * eLpNorm ((Real.exp ∘ f) + (Real.exp ∘ g)) q P :=
      eLpNorm_smul_le_mul_eLpNorm (p := q) (q := q) (r := p) h₁ h₂
    _ ≤ _ := by
      have hadd : eLpNorm ((Real.exp ∘ f) + (Real.exp ∘ g)) q P ≤
          eLpNorm (Real.exp ∘ f) q P + eLpNorm (Real.exp ∘ g) q P := eLpNorm_add_le hq
      gcongr

end KPZ.Foundations.Adapted
