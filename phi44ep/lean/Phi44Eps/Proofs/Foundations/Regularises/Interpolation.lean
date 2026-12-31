module

public import Phi44Eps.Proofs.Foundations.Regularises.Averages
public import Phi44Eps.Proofs.Foundations.Regularises.Form
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Main
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The derivative of `P_a (P_{t-a} f)²`

Paper `paper/phi44eps.tex`, line 6599: "the derivative of `P_a(P_{t-a}f)²` in `a` is `2 P_a |∇P_{t-a}f|²`". We prove it integrated against a
function `g`, for bounded `f` and `g` (`hasDerivAt_interpolation`): with `g_a = P_a g` and `f_a = P_{t-a} f`,
`d/da ∫ g_a f_a² dμ = 2 ∫ g_a |B ∂f_a|² dμ`.

Only the derivative of `∫ h P_s k dμ` in `s` is known, so the products are expanded at the time `a`:
`∫ g_b f_b² = 2 ∫ (g_a f_a) f_b + ∫ f_a² g_b - 2 ∫ g_a f_a² + R(b)` with `|R(b)| ≤ C (‖f_b - f_a‖² + ‖g_b - g_a‖²)`.
By the symmetry `‖P_b h - P_a h‖² = q(2b) - 2 q(a+b) + q(2a)` with `q(s) = ∫ h P_s h dμ`; its derivative at `b = a` is zero
(`hasDerivAt_increment`). So no continuity of `s ↦ ∂P_s h` is needed.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Matrix Topology

namespace Phi44Eps.Proofs.Regularises

open _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ}

theorem hasDerivAt_pairing (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f)
    (hg : IsPolyC1 g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ u, g u * flowAverage Φ P s.toNNReal f u ∂gibbsMeasure U)
      (-∫ u, gradForm B g (flowAverage Φ P t.toNNReal f) u ∂gibbsMeasure U) t :=
  ((diffusionGradient X B U hB hU Ω P W Φ hΦ).2 f hf).2.2 g hg t ht

/-- The increments of `P_s h` in `L²(μ)` are of smaller order than the square root of the increment of the time. -/
theorem hasDerivAt_increment (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {h : (X → ℝ) → ℝ} (hh : IsPolyC1 h)
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun b : ℝ => ∫ u, (flowAverage Φ P b.toNNReal h u - flowAverage Φ P a.toNNReal h u) ^ 2 ∂gibbsMeasure U) 0 a := by
  let q : ℝ → ℝ := fun s => ∫ u, h u * flowAverage Φ P s.toNNReal h u ∂gibbsMeasure U
  have hP (s : ℝ≥0) := isPolyC1_flowAverage hB hU hΦ hh s
  have hq (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      ∫ u, flowAverage Φ P s.toNNReal h u * flowAverage Φ P t.toNNReal h u ∂gibbsMeasure U = q (s + t) := by
    simp only [q]
    rw [Real.toNNReal_add hs ht, ← flowAverage_add hB hU hΦ hh,
      integral_mul_flowAverage hB hU hΦ (hP _).growth (hP _).contDiff.continuous hh.growth hh.contDiff.continuous]
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt q d (a + a) := ⟨_, hasDerivAt_pairing hB hU hΦ hh hh (add_pos ha ha)⟩
  have h1 : HasDerivAt (fun b : ℝ => q (b + b)) (d * (1 + 1)) a := HasDerivAt.comp a (h₂ := q) (h := fun b : ℝ => b + b) hd ((hasDerivAt_id a).add (hasDerivAt_id a))
  have h2 : HasDerivAt (fun b : ℝ => q (b + a)) (d * 1) a := HasDerivAt.comp a (h₂ := q) (h := fun b : ℝ => b + a) hd ((hasDerivAt_id a).add_const a)
  have h3 := (h1.sub (h2.const_mul 2)).add_const (q (a + a))
  refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ha] with b hb
  have hi (s t : ℝ≥0) : Integrable (fun u => flowAverage Φ P s h u * flowAverage Φ P t h u) (gibbsMeasure U) :=
    integrable_gibbs hU (growth_mul (hP s).growth (hP t).growth) ((hP s).contDiff.continuous.mul (hP t).contDiff.continuous)
  have e : (fun u => (flowAverage Φ P b.toNNReal h u - flowAverage Φ P a.toNNReal h u) ^ 2) = fun u =>
      flowAverage Φ P b.toNNReal h u * flowAverage Φ P b.toNNReal h u - 2 * (flowAverage Φ P b.toNNReal h u * flowAverage Φ P a.toNNReal h u) +
        flowAverage Φ P a.toNNReal h u * flowAverage Φ P a.toNNReal h u := by
    funext u
    ring
  have hi' : Integrable (fun u => flowAverage Φ P b.toNNReal h u * flowAverage Φ P b.toNNReal h u -
      2 * (flowAverage Φ P b.toNNReal h u * flowAverage Φ P a.toNNReal h u)) (gibbsMeasure U) := (hi _ _).sub ((hi _ _).const_mul 2)
  rw [e, integral_add hi' (hi _ _), integral_sub (hi _ _) ((hi _ _).const_mul 2), integral_const_mul,
    hq b b hb.le hb.le, hq b a hb.le ha.le, hq a a ha.le ha.le]
  rfl

/-- A function which is bounded by a function with a zero of second order. -/
private theorem hasDerivAt_zero_of_le {M E : ℝ → ℝ} {a : ℝ} (hE : HasDerivAt E 0 a) (h0 : E a = 0) (hM : ∀ b, |M b| ≤ E b) : HasDerivAt M 0 a := by
  have hM0 : M a = 0 := abs_nonpos_iff.1 (h0 ▸ hM a)
  rw [hasDerivAt_iff_isLittleO] at hE ⊢
  simp only [h0, hM0, sub_zero, smul_zero] at hE ⊢
  exact (Asymptotics.isBigO_of_le _ fun b => (hM b).trans (le_abs_self _)).trans_isLittleO hE

private theorem remainder_le {g₀ g₁ f₀ f₁ C D : ℝ} (hg : |g₀| ≤ C) (hf₀ : |f₀| ≤ D) (hf₁ : |f₁| ≤ D) :
    |g₁ * f₁ ^ 2 - (2 * (g₀ * f₀ * f₁) + f₀ ^ 2 * g₁ - 2 * (g₀ * f₀ * f₀))| ≤ (C + D) * ((f₁ - f₀) ^ 2 + (g₁ - g₀) ^ 2) := by
  have e : g₁ * f₁ ^ 2 - (2 * (g₀ * f₀ * f₁) + f₀ ^ 2 * g₁ - 2 * (g₀ * f₀ * f₀)) = g₀ * (f₁ - f₀) ^ 2 + (g₁ - g₀) * (f₁ - f₀) * (f₁ + f₀) := by ring
  have hC := (abs_nonneg _).trans hg
  have hD := (abs_nonneg _).trans hf₀
  have h1 : |g₀ * (f₁ - f₀) ^ 2| ≤ C * (f₁ - f₀) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (f₁ - f₀))]
    exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
  have h2 : |(g₁ - g₀) * (f₁ - f₀) * (f₁ + f₀)| ≤ |g₁ - g₀| * |f₁ - f₀| * (2 * D) := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
    linarith only [hf₀, hf₁]
  have h3 : |g₁ - g₀| * |f₁ - f₀| * (2 * D) ≤ D * ((f₁ - f₀) ^ 2 + (g₁ - g₀) ^ 2) := by
    have h := two_mul_le_add_sq |g₁ - g₀| |f₁ - f₀|
    rw [sq_abs, sq_abs] at h
    have h' := mul_le_mul_of_nonneg_left h hD
    linarith only [h']
  have h4 := mul_nonneg hC (sq_nonneg (g₁ - g₀))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, h3, h4]

/-- **The derivative of `P_a (P_{t-a} f)²`**, integrated against `g`. -/
theorem hasDerivAt_interpolation (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f)
    (hg : IsPolyC1 g) {C D : ℝ} (hgC : ∀ u, |g u| ≤ C) (hfD : ∀ u, |f u| ≤ D) {t a : ℝ} (ha : 0 < a) (hat : a < t) :
    HasDerivAt (fun b : ℝ => ∫ u, flowAverage Φ P b.toNNReal g u * flowAverage Φ P (t - b).toNNReal f u ^ 2 ∂gibbsMeasure U)
      (2 * ∫ u, flowAverage Φ P a.toNNReal g u * gradForm B (flowAverage Φ P (t - a).toNNReal f) (flowAverage Φ P (t - a).toNNReal f) u ∂gibbsMeasure U) a := by
  have hta : 0 < t - a := sub_pos.2 hat
  let G : ℝ → (X → ℝ) → ℝ := fun b => flowAverage Φ P b.toNNReal g
  let F : ℝ → (X → ℝ) → ℝ := fun b => flowAverage Φ P (t - b).toNNReal f
  have hG (b : ℝ) : IsPolyC1 (G b) := isPolyC1_flowAverage hB hU hΦ hg _
  have hF (b : ℝ) : IsPolyC1 (F b) := isPolyC1_flowAverage hB hU hΦ hf _
  have hint {H : (X → ℝ) → ℝ} (hH : IsPolyC1 H) : Integrable H (gibbsMeasure U) := integrable_gibbs hU hH.growth hH.contDiff.continuous
  have hGF := isPolyC1_mul (hG a) (hF a)
  have hF2 := isPolyC1_sq (hF a)
  have hrev : HasDerivAt (fun b : ℝ => t - b) (-1) a := by simpa using (hasDerivAt_id a).const_sub t
  -- the part which is linear in the increments
  let L : ℝ → ℝ := fun b => 2 * (∫ u, G a u * F a u * F b u ∂gibbsMeasure U) + (∫ u, F a u ^ 2 * G b u ∂gibbsMeasure U) -
    2 * ∫ u, G a u * F a u * F a u ∂gibbsMeasure U
  have hL : HasDerivAt L (2 * ∫ u, G a u * gradForm B (F a) (F a) u ∂gibbsMeasure U) a := by
    have h1 : HasDerivAt (fun b : ℝ => ∫ u, G a u * F a u * F b u ∂gibbsMeasure U)
        ((-∫ u, gradForm B (fun u => G a u * F a u) (F a) u ∂gibbsMeasure U) * -1) a :=
      HasDerivAt.comp a (h₂ := fun s : ℝ => ∫ u, G a u * F a u * flowAverage Φ P s.toNNReal f u ∂gibbsMeasure U) (hasDerivAt_pairing hB hU hΦ hf hGF hta) hrev
    have h2 : HasDerivAt (fun b : ℝ => ∫ u, F a u ^ 2 * G b u ∂gibbsMeasure U) (-∫ u, gradForm B (fun u => F a u ^ 2) (G a) u ∂gibbsMeasure U) a :=
      hasDerivAt_pairing hB hU hΦ hg hF2 ha
    have i1 : Integrable (gradForm B (fun u => G a u * F a u) (F a)) (gibbsMeasure U) :=
      integrable_gibbs hU (growth_gradForm B hGF (hF a)) (continuous_gradForm B hGF.contDiff (hF a).contDiff)
    have i2 : Integrable (gradForm B (fun u => F a u ^ 2) (G a)) (gibbsMeasure U) :=
      integrable_gibbs hU (growth_gradForm B hF2 (hG a)) (continuous_gradForm B hF2.contDiff (hG a).contDiff)
    refine (((h1.const_mul 2).add h2).sub_const _).congr_deriv ?_
    rw [← integral_const_mul, ← integral_congr_ae (ae_of_all _ fun u => gradForm_leibniz B (hF a) (hG a) u), integral_sub (i1.const_mul 2) i2,
      integral_const_mul]
    ring
  -- the increments
  let E : ℝ → ℝ := fun b => (C + D) * ((∫ u, (F b u - F a u) ^ 2 ∂gibbsMeasure U) + ∫ u, (G b u - G a u) ^ 2 ∂gibbsMeasure U)
  have hE : HasDerivAt E 0 a := by
    have h1 : HasDerivAt (fun b : ℝ => ∫ u, (F b u - F a u) ^ 2 ∂gibbsMeasure U) (0 * -1) a :=
      HasDerivAt.comp a (h₂ := fun s : ℝ => ∫ u, (flowAverage Φ P s.toNNReal f u - F a u) ^ 2 ∂gibbsMeasure U) (hasDerivAt_increment hB hU hΦ hf hta) hrev
    exact ((h1.add (hasDerivAt_increment hB hU hΦ hg ha)).const_mul (C + D)).congr_deriv (by ring)
  have hE0 : E a = 0 := by simp [E]
  let M : ℝ → ℝ := fun b => (∫ u, G b u * F b u ^ 2 ∂gibbsMeasure U) - L b
  have hM (b : ℝ) : |M b| ≤ E b := by
    have j0 := hint (isPolyC1_mul (hG b) (isPolyC1_sq (hF b)))
    have j1 := (hint (isPolyC1_mul hGF (hF b))).const_mul 2
    have j2 := hint (isPolyC1_mul hF2 (hG b))
    have j3 := (hint (isPolyC1_mul hGF (hF a))).const_mul 2
    have k1 := hint (isPolyC1_sq (isPolyC1_sub (hF b) (hF a)))
    have k2 := hint (isPolyC1_sq (isPolyC1_sub (hG b) (hG a)))
    have e : M b = ∫ u, (G b u * F b u ^ 2 - (2 * (G a u * F a u * F b u) + F a u ^ 2 * G b u - 2 * (G a u * F a u * F a u))) ∂gibbsMeasure U := by
      have j12 : Integrable (fun u => 2 * (G a u * F a u * F b u) + F a u ^ 2 * G b u) (gibbsMeasure U) := j1.add j2
      have j123 : Integrable (fun u => 2 * (G a u * F a u * F b u) + F a u ^ 2 * G b u - 2 * (G a u * F a u * F a u)) (gibbsMeasure U) := j12.sub j3
      rw [integral_sub j0 j123, integral_sub j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul]
    have e' : E b = ∫ u, (C + D) * ((F b u - F a u) ^ 2 + (G b u - G a u) ^ 2) ∂gibbsMeasure U := by
      rw [integral_const_mul, integral_add k1 k2]
    rw [e, e', ← Real.norm_eq_abs]
    have b0 (u : X → ℝ) : |G a u| ≤ C := abs_flowAverage_le hgC _ u
    have b1 (c : ℝ) (u : X → ℝ) : |F c u| ≤ D := abs_flowAverage_le hfD _ u
    have k : Integrable (fun u => (C + D) * ((F b u - F a u) ^ 2 + (G b u - G a u) ^ 2)) (gibbsMeasure U) := (k1.add k2).const_mul _
    refine norm_integral_le_of_norm_le k (ae_of_all _ fun u => ?_)
    exact remainder_le (g₁ := G b u) (b0 u) (b1 a u) (b1 b u)
  have h := hL.add (hasDerivAt_zero_of_le hE hE0 hM)
  rw [add_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
  change ∫ u, G b u * F b u ^ 2 ∂gibbsMeasure U = L b + ((∫ u, G b u * F b u ^ 2 ∂gibbsMeasure U) - L b)
  ring

/-- `∫ P_a g (P_{t-a} f)² dμ` is continuous in `a`. -/
theorem continuous_interpolation (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f)
    (hg : IsPolyC1 g) {C D : ℝ} (hgC : ∀ u, |g u| ≤ C) (hfD : ∀ u, |f u| ≤ D) (t : ℝ) :
    Continuous fun b : ℝ => ∫ u, flowAverage Φ P b.toNNReal g u * flowAverage Φ P (t - b).toNNReal f u ^ 2 ∂gibbsMeasure U := by
  have hprob := hU.isProbabilityMeasure
  refine continuous_of_dominated (bound := fun _ => C * D ^ 2) (fun b => ?_) (fun b => ae_of_all _ fun u => ?_) (integrable_const _) (ae_of_all _ fun u => ?_)
  · exact ((isPolyC1_flowAverage hB hU hΦ hg _).contDiff.continuous.mul
      ((isPolyC1_flowAverage hB hU hΦ hf _).contDiff.continuous.pow 2)).aestronglyMeasurable
  · have h1 := abs_flowAverage_le (P := P) (Φ := Φ) hgC b.toNNReal u
    rw [norm_mul, norm_pow]
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (abs_flowAverage_le hfD _ u) 2) (by positivity) ((abs_nonneg _).trans h1)
  · exact ((continuous_flowAverage_time hB hU hΦ hg.contDiff.continuous hgC u).comp continuous_real_toNNReal).mul
      (((continuous_flowAverage_time hB hU hΦ hf.contDiff.continuous hfD u).comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))).pow 2)

end Phi44Eps.Proofs.Regularises
