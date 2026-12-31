module

public import SigmaModel.Proofs.Bg.Sphere.Polar.Polar
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches

/-! Spherical noise variation in the pole, for L3836–L3842. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.Bg.SpherePolar

private theorem normalizer_eq {n : ℕ} (b : ℝ) (u v : Sph n) :
    LocDerivative.normalizer b u = LocDerivative.normalizer b v := by
  obtain ⟨g, hg⟩ := exists_spinRotation u v
  have hp := spinRotation_measurePreserving g
  have he := hp.integral_comp (spinRotation g).measurableEmbedding
    (fun q : Sph n => Real.exp (-b * ‖(q : Amb n) - (v : Amb n)‖ ^ 2 / 2))
  simpa only [LocDerivative.normalizer, ← Subtype.dist_eq, ← dist_eq_norm_sub, ← hg,
    spinRotation_dist] using he

theorem outputDensity_integral {n : ℕ} (hn : 0 < n) (b : ℝ) (u : Sph n) :
    ∫ q, outputDensity b u q ∂sphUnif n = 1 := by
  let _ := isProbabilityMeasure_sphUnif hn
  have hp : 0 < LocDerivative.normalizer b u :=
    LocDerivative.integral_pos_compact _ (by fun_prop) (fun _ => Real.exp_pos _)
  unfold outputDensity
  rw [integral_div]
  exact div_self hp.ne'

private theorem exp_diff_le (a c : ℝ) :
    Real.exp a - Real.exp c ≤ Real.exp a * (a - c) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c - a))
    (Real.exp_nonneg a)
  rw [← Real.exp_add, show a + (c - a) = c by ring] at he
  linarith

private theorem density_diff_le {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (u v q : Sph n) :
    outputDensity b u q - outputDensity b v q ≤
      b * dist u v * (dist u q + dist u v / 2) * outputDensity b u q := by
  let a := -b * dist u q ^ 2 / 2
  let c := -b * dist v q ^ 2 / 2
  let z := LocDerivative.normalizer b u
  have hz : 0 ≤ z := integral_nonneg fun _ => Real.exp_nonneg _
  have ha : outputDensity b u q = Real.exp a / z := by
    rw [outputDensity, show ‖(q : Amb n) - (u : Amb n)‖ = dist u q by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub]]
    rfl
  have hc : outputDensity b v q = Real.exp c / z := by
    rw [outputDensity, show ‖(q : Amb n) - (v : Amb n)‖ = dist v q by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub]]
    change Real.exp c / LocDerivative.normalizer b v = _
    rw [← normalizer_eq b u v]
  have htri := dist_triangle v u q
  rw [dist_comm v u] at htri
  have hsq : dist v q ^ 2 ≤ (dist u v + dist u q) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htri 2
  have hdiff : a - c ≤ b * dist u v * (dist u q + dist u v / 2) := by
    dsimp [a, c]
    nlinarith [mul_le_mul_of_nonneg_left hsq hb]
  rw [ha, hc, ← sub_div]
  calc
    _ ≤ (Real.exp a * (a - c)) / z := div_le_div_of_nonneg_right (exp_diff_le a c) hz
    _ ≤ _ := by
      rw [mul_comm (Real.exp a), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hdiff (div_nonneg (Real.exp_nonneg _) hz)

private theorem abs_density_diff_le {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (u v q : Sph n) :
    |outputDensity b u q - outputDensity b v q| ≤
      b * dist u v * ((outputDensity b u q * dist u q + outputDensity b v q * dist v q) +
        dist u v / 2 * (outputDensity b u q + outputDensity b v q)) := by
  have hu := density_diff_le hb u v q
  have hv := density_diff_le hb v u q
  rw [dist_comm v u] at hv
  have h₁ : 0 ≤ b * dist u v * (dist u q + dist u v / 2) * outputDensity b u q :=
    by exact mul_nonneg (by positivity) (outputDensity_nonneg _ _ _)
  have h₂ : 0 ≤ b * dist u v * (dist v q + dist u v / 2) * outputDensity b v q :=
    by exact mul_nonneg (by positivity) (outputDensity_nonneg _ _ _)
  rw [abs_le]
  constructor <;> linarith only [hu, hv, h₁, h₂,
    show b * dist u v * ((outputDensity b u q * dist u q +
      outputDensity b v q * dist v q) + dist u v / 2 *
        (outputDensity b u q + outputDensity b v q)) =
      b * dist u v * (dist u q + dist u v / 2) * outputDensity b u q +
      b * dist u v * (dist v q + dist u v / 2) * outputDensity b v q by ring]

/-- Total variation in the unit pole is bounded by the noise scale times the chord. -/
theorem noise_variation (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 1 ≤ b → ∀ u v : Sph n,
      (∫ q, |outputDensity b u q - outputDensity b v q| ∂sphUnif n) ≤
        C * Real.sqrt b * dist u v := by
  obtain ⟨C, hC, hpolar⟩ := SpherePolar.proof n hn
  let _ := isProbabilityMeasure_sphUnif hn
  refine ⟨2 * C + 2, by positivity, ?_⟩
  intro b hb u v
  have hi (w : Sph n) : Integrable (outputDensity b w) (sphUnif n) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold outputDensity
      fun_prop
    · exact HasCompactSupport.of_compactSpace _
  have hm (w : Sph n) := outputDensity_integral hn b w
  have hd : Integrable (fun q => |outputDensity b u q - outputDensity b v q|) (sphUnif n) :=
    ((hi u).sub (hi v)).abs
  have hsqrt : 0 < Real.sqrt b := Real.sqrt_pos.2 (by linarith)
  by_cases hlarge : 1 ≤ Real.sqrt b * dist u v
  · calc
      _ ≤ ∫ q, outputDensity b u q + outputDensity b v q ∂sphUnif n := by
        apply integral_mono hd ((hi u).add (hi v))
        intro q
        change |outputDensity b u q - outputDensity b v q| ≤
          outputDensity b u q + outputDensity b v q
        rw [abs_le]
        constructor <;> linarith [outputDensity_nonneg b u q, outputDensity_nonneg b v q]
      _ = 2 := by rw [integral_add (hi u) (hi v), hm u, hm v]; norm_num
      _ ≤ _ := by nlinarith
  · obtain ⟨hu, hu'⟩ := hpolar b hb u
    obtain ⟨hv, hv'⟩ := hpolar b hb v
    have hsum := (hu.add hv).add (((hi u).add (hi v)).const_mul (dist u v / 2))
    have hbound : (∫ q, |outputDensity b u q - outputDensity b v q| ∂sphUnif n) ≤
        b * dist u v * (C / Real.sqrt b + C / Real.sqrt b + dist u v) := by
      calc
        _ ≤ ∫ q, b * dist u v * ((outputDensity b u q * dist u q +
            outputDensity b v q * dist v q) +
            dist u v / 2 * (outputDensity b u q + outputDensity b v q)) ∂sphUnif n :=
          integral_mono hd (hsum.const_mul _) (abs_density_diff_le (by linarith) u v)
        _ ≤ _ := by
          rw [integral_const_mul]
          change b * dist u v * (∫ q, ((fun q => outputDensity b u q * dist u q) +
            (fun q => outputDensity b v q * dist v q)) q +
              dist u v / 2 * (outputDensity b (u : Amb n) + outputDensity b (v : Amb n)) q
                ∂sphUnif n) ≤ _
          rw [integral_add (hu.add hv) (((hi u).add (hi v)).const_mul _)]
          simp only [Pi.add_apply]
          rw [integral_add hu hv, integral_const_mul, integral_add (hi u) (hi v), hm u, hm v]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
    have hsmall : dist u v ≤ (Real.sqrt b)⁻¹ := by
      rw [← one_div, le_div_iff₀ hsqrt]
      linarith [mul_comm (dist u v) (Real.sqrt b)]
    calc
      _ ≤ b * dist u v * (C / Real.sqrt b + C / Real.sqrt b + dist u v) := hbound
      _ ≤ b * dist u v * (C / Real.sqrt b + C / Real.sqrt b + (Real.sqrt b)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * C + 1) * Real.sqrt b * dist u v := by
        have he := Real.sq_sqrt (show 0 ≤ b by linarith)
        field_simp
        nlinarith [congrArg (fun x : ℝ => x * dist u v * (2 * C + 1)) he]
      _ ≤ _ := by gcongr; linarith

end SigmaModel.Bg.SpherePolar

