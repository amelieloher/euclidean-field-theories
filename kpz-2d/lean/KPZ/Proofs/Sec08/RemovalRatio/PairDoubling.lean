module

public import KPZ.Statements.Sec08.Moments
public import KPZ.Proofs.Sec08.RemovalRatio.MidpointLaw
public import KPZ.Proofs.Sec08.RemovalRatio.Interaction
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Sec08.RemovalRatio.Kernels
import KPZ.Proofs.Sec08.RemovalRatio.MidpointPair
import KPZ.Proofs.Sec08.RemovalRatio.Segment
import KPZ.Proofs.Sec08.Resolvent.Mollifier

/-!
# Testing both revealed halves at the next scale

The deterministic estimate inside the conditional expectation of
Step 2 of the proof of Lemma 8.5.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Removal

/-- The nonnegative pair potential is uniformly bounded in space at fixed parameters. -/
public theorem ratio_pairPotential_bounds (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) :
    Continuous (periodize l (pairPotential η d v)) ∧ ∀ x,
      0 ≤ periodize l (pairPotential η d v) x ∧
        periodize l (pairPotential η d v) x ≤ v * rescale d η.autocorr 0 := by
  have he : periodize l (pairPotential η d v) =
      fun x => v * periodize l (rescale d η.autocorr) x := by
    funext x
    simp only [periodize, pairPotential, tsum_mul_left]
  rw [he]
  refine ⟨continuous_const.mul (resolvent_continuous_periodize_autocorr η hd hl), fun x => ?_⟩
  obtain ⟨h0, h1⟩ := resolvent_periodize_autocorr_bounds η hd hl hdl x
  exact ⟨mul_nonneg hv h0, mul_le_mul_of_nonneg_left h1 hv⟩

private theorem lintegral_const_pair_bound {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal ((a ^ 2 + b ^ 2) / 2) := by
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (a - b)])

private theorem test_clamp_left {s h r : ℝ} (hr : 0 < r) (hh : r ≤ h)
    (w : Plane → ℝ) (F : Plane → ℝ≥0∞) (X Y : Path) :
    interaction w s (s + r) (Path.clamp s (s + h) X - Path.clamp s (s + h) Y) *
      F (Path.clamp s (s + h) X (s + r) - Path.clamp s (s + h) Y (s + r)) =
      interaction w s (s + r) (X - Y) * F (X (s + r) - Y (s + r)) := by
  have hi : ∫ t in s..(s + r), w ((Path.clamp s (s + h) X - Path.clamp s (s + h) Y) t) =
      ∫ t in s..(s + r), w ((X - Y) t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : s ≤ s + r)] at ht
    have hth : t ≤ s + h := by linarith [ht.2]
    exact congrArg w (congrArg₂ (· - ·)
      (Foundations.FeynmanKac.clamp_apply_of_mem X ht.1 hth)
      (Foundations.FeynmanKac.clamp_apply_of_mem Y ht.1 hth))
  rw [interaction, interaction, hi, Foundations.FeynmanKac.clamp_apply_of_mem X
    (by linarith : s ≤ s + r) (by linarith : s + r ≤ s + h),
    Foundations.FeynmanKac.clamp_apply_of_mem Y
      (by linarith : s ≤ s + r) (by linarith : s + r ≤ s + h)]

private theorem test_clamp_right {s h r : ℝ} (hr : 0 < r) (hh : r ≤ h)
    (w : Plane → ℝ) (F : Plane → ℝ≥0∞) (X Y : Path) :
    interaction w (s + 2 * h - r) (s + 2 * h)
      (Path.clamp (s + h) (s + 2 * h) X - Path.clamp (s + h) (s + 2 * h) Y) *
      F (Path.clamp (s + h) (s + 2 * h) X (s + 2 * h - r) -
        Path.clamp (s + h) (s + 2 * h) Y (s + 2 * h - r)) =
      interaction w (s + 2 * h - r) (s + 2 * h) (X - Y) *
        F (X (s + 2 * h - r) - Y (s + 2 * h - r)) := by
  have hi : ∫ t in (s + 2 * h - r)..(s + 2 * h),
      w ((Path.clamp (s + h) (s + 2 * h) X - Path.clamp (s + h) (s + 2 * h) Y) t) =
      ∫ t in (s + 2 * h - r)..(s + 2 * h), w ((X - Y) t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : s + 2 * h - r ≤ s + 2 * h)] at ht
    have hth : s + h ≤ t := by linarith [ht.1]
    exact congrArg w (congrArg₂ (· - ·)
      (Foundations.FeynmanKac.clamp_apply_of_mem X hth ht.2)
      (Foundations.FeynmanKac.clamp_apply_of_mem Y hth ht.2))
  rw [interaction, interaction, hi, Foundations.FeynmanKac.clamp_apply_of_mem X
    (by linarith : s + h ≤ s + 2 * h - r) (by linarith : s + 2 * h - r ≤ s + 2 * h),
    Foundations.FeynmanKac.clamp_apply_of_mem Y
      (by linarith : s + h ≤ s + 2 * h - r) (by linarith : s + 2 * h - r ≤ s + 2 * h)]

/-- Bound the product of two short-segment tests integrated over the bridges
before the reveal. Each test may be the constant one or the logarithmic power. -/
public theorem ratio_short_pair_test (hK : Moments.partKernel.Stmt) (η : Mollifier)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (m : ℝ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      8 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {s h r : ℝ}, 0 < r → r ≤ 4 → 3 * r ≤ h → ∀ q : Option Plane, ∀ x x' y y' : Plane,
      ∀ {F G : Plane → ℝ≥0∞}, Measurable F → Measurable G →
      (∀ u, F u ≤ ENNReal.ofReal (logProfile d l (2 * r) u ^ (2 * m))) →
      (∀ u, G u ≤ ENNReal.ofReal (logProfile d l (2 * r) u ^ (2 * m))) →
      (∫⁻ p : Path × Path, (midpointInsertion q (s + h) p.1 * midpointInsertion q (s + h) p.2) *
        ((interaction (periodize l (pairPotential η d v)) s (s + r) (p.1 - p.2) *
          F (p.1 (s + r) - p.2 (s + r))) *
         (interaction (periodize l (pairPotential η d v)) (s + 2 * h - r) (s + 2 * h) (p.1 - p.2) *
          G (p.1 (s + 2 * h - r) - p.2 (s + 2 * h - r))))
        ∂((bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y'))) ≤
      (midpointNormalizer h q x y * midpointNormalizer h q x' y') *
        ENNReal.ofReal (C * ((logProfile d l r (x - x')) ^ 2 +
          (logProfile d l r (y - y')) ^ 2)) := by
  obtain ⟨C, hC, hTest⟩ := ratio_kernel_log_moment hK η C₀ hC₀ m hm
  let D := (3 / 2 : ℝ) * C
  have hD : 0 < D := by positivity
  refine ⟨D ^ 2 / 2, by positivity, ?_⟩
  intro d v hw l hl hdl s h r hr hr4 hhr q x x' y y' F G hF hG hFB hGB
  have hh : 0 < h := by linarith
  have hrh : r ≤ h := by linarith
  have hl0 : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl
  let w := periodize l (pairPotential η d v)
  have hwM : Measurable w := (ratio_pairPotential_bounds η hw.d_pos hw.v_pos.le hl0 hdl).1.measurable
  let T (a b : ℝ) (f : Plane → ℝ≥0∞) (p : Path × Path) :=
    interaction w a b (p.1 - p.2) * f (p.1 b - p.2 b)
  let U (p : Path × Path) :=
    interaction w (s + 2 * h - r) (s + 2 * h) (p.1 - p.2) *
      G (p.1 (s + 2 * h - r) - p.2 (s + 2 * h - r))
  have hsub : Measurable (fun p : Path × Path => p.1 - p.2) :=
    ContinuousMap.measurable_iff_eval.2 fun u =>
      ((ContinuousMap.measurable_eval u).comp measurable_fst).sub
        ((ContinuousMap.measurable_eval u).comp measurable_snd)
  have hT : Measurable (T s (s + r) F) := by
    exact ((measurable_interaction hwM s (s + r)).comp hsub).mul
      (hF.comp ((ContinuousMap.measurable_eval (s + r)).comp hsub))
  have hU : Measurable U := by
    exact ((measurable_interaction hwM (s + 2 * h - r) (s + 2 * h)).comp hsub).mul
      (hG.comp ((ContinuousMap.measurable_eval (s + 2 * h - r)).comp hsub))
  have hleft (p : Path × Path) :
      T s (s + r) F (Path.clamp s (s + h) p.1, Path.clamp s (s + h) p.2) =
        T s (s + r) F p := test_clamp_left hr hrh w F p.1 p.2
  have hright (p : Path × Path) :
      U (Path.clamp (s + h) (s + 2 * h) p.1, Path.clamp (s + h) (s + 2 * h) p.2) =
        U p := test_clamp_right hr hrh w G p.1 p.2
  have hsplit := ratio_midpoint_pair (s := s) hh q x x' y y' hT hU
  let μ := (bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y')
  let W (p : Path × Path) := midpointInsertion q (s + h) p.1 * midpointInsertion q (s + h) p.2
  let E (p : Path × Path) := T s (s + r) F (Path.clamp s (s + h) p.1, Path.clamp s (s + h) p.2) *
    U (Path.clamp (s + h) (s + 2 * h) p.1, Path.clamp (s + h) (s + 2 * h) p.2)
  have heq : (∫⁻ p, W p * (T s (s + r) F p * U p) ∂μ) = ∫⁻ p, W p * E p ∂μ := by
    refine lintegral_congr fun p => ?_
    exact congrArg (W p * ·) (congrArg₂ (· * ·) (hleft p).symm (hright p).symm)
  change (∫⁻ p, W p * (T s (s + r) F p * U p) ∂μ) ≤ _
  rw [heq]
  clear heq
  change (∫⁻ p, W p * E p ∂μ) = _ at hsplit
  rw [hsplit]
  apply mul_le_mul_right
  let L (z : Plane) := logProfile d l r z
  have hL (z : Plane) : 0 ≤ L z :=
    (zero_le_one : (0 : ℝ) ≤ 1).trans (le_add_of_nonneg_right (le_max_left _ _))
  have hbound {f : Plane → ℝ≥0∞} (hf : Measurable f)
      (hB : ∀ u, f u ≤ ENNReal.ofReal (logProfile d l (2 * r) u ^ (2 * m)))
      (x x' a a' : Plane) :
      (∫⁻ p : Path × Path, T 0 r f p ∂((bridge 0 h x a).prod (bridge 0 h x' a'))) ≤
        ENNReal.ofReal (D * L (x - x')) := by
    refine (ratio_relative_initial_segment η d v l hwM hr hhr x x' a a' hf).trans ?_
    have hlog := hTest hw hl hdl hr hr4 (h⁻¹ • ((a - a') - (x - x'))) (x - x')
    refine (mul_le_mul_right ((lintegral_mono fun u => mul_le_mul_right (hB u) _).trans hlog) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    congr 1
    simp [D, L, mul_assoc]
  let _ := midpointMeasure_probability hh q x y
  let _ := midpointMeasure_probability hh q x' y'
  refine (lintegral_mono fun u => lintegral_mono
    (g := fun _ => ENNReal.ofReal (D ^ 2 / 2 * (L (x - x') ^ 2 + L (y - y') ^ 2)))
    fun u' => ?_).trans_eq ?_
  · have hs : s + h - s = h := by ring
    have ht : s + 2 * h - (s + h) = h := by ring
    have h₁ : (∫⁻ p, T s (s + r) F p ∂((bridge s (s + h) x u).prod (bridge s (s + h) x' u'))) ≤
        ENNReal.ofReal (D * L (x - x')) := by
      unfold T
      rw [ratio_interaction_translate hwM s (s + h) r x x' u u' hF, hs]
      exact hbound hF hFB x x' u u'
    have h₂ : (∫⁻ p, U p ∂((bridge (s + h) (s + 2 * h) u y).prod
        (bridge (s + h) (s + 2 * h) u' y'))) ≤ ENNReal.ofReal (D * L (y - y')) := by
      unfold U
      rw [ratio_interaction_reverse hwM (by linarith : s + h < s + 2 * h) r u u' y y' hG, ht]
      exact hbound hG hGB y y' u u'
    refine (mul_le_mul' h₁ h₂).trans ((lintegral_const_pair_bound
      (mul_nonneg hD.le (hL _))).trans_eq ?_)
    congr 1
    ring
  · simp only [lintegral_const, measure_univ, mul_one]
    rfl

end KPZ.Removal
