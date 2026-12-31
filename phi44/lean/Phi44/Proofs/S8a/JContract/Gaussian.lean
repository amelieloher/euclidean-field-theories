module

public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Defs.S8a.StepObjects
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The one-step Gaussian reference law and its site moments
-/

open Matrix MeasureTheory ProbabilityTheory Finset Filter
open scoped Matrix NNReal

namespace Phi44.Proofs.JContract

private theorem gibbs_add_const {X : Type*} [Fintype X] (H : (X → ℝ) → ℝ) (c : ℝ) :
    gibbsLaw (fun x => H x + c) = gibbsLaw H := by
  unfold gibbsLaw Measure.tilted
  congr 1
  funext x
  simp_rw [neg_add, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos (-c)).ne']

private theorem square_noise {X Y : Type*} [Fintype X] [Fintype Y]
    (T : Matrix Y X ℝ) (x : X → ℝ) (z : Y → ℝ) :
    (∑ y, ((T *ᵥ x) y - z y) ^ 2) =
      (x ⬝ᵥ ((Tᵀ * T) *ᵥ x)) - 2 * ((Tᵀ *ᵥ z) ⬝ᵥ x) + (z ⬝ᵥ z) := by
  have hcross : (Tᵀ *ᵥ z) ⬝ᵥ x = z ⬝ᵥ (T *ᵥ x) := by
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  rw [hcross, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The conditional law for the reference energy has mean `J_m z` and
covariance `Γ_m`. -/
public theorem referenceLaw (hquad : GibbsLaw.quadratic.Stmt)
    (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (hC : (refCov b m (b * N) ν t).PosDef) (z : TorusField N) :
    HasGibbsDensity (conditionalPotential b (refQuad b m (b * N) ν t) z) ∧
    (refGamma b m N ν t).PosSemidef ∧
    conditionalLaw b (refQuad b m (b * N) ν t) z =
      (multivariateGaussian (WithLp.toLp 2 (refJ b m N ν t *ᵥ z))
        (refGamma b m N ν t)).map WithLp.ofLp := by
  let T := blockAvg b N
  let C := refCov b m (b * N) ν t
  let A := C⁻¹ + Tᵀ * T
  have hA : A.PosDef := hC.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T)
  have he (x : TorusField (b * N)) :
      conditionalPotential b (fun u => 1 / 2 * (u ⬝ᵥ (C⁻¹ *ᵥ u))) z x =
        (1 / 2 * (x ⬝ᵥ (A *ᵥ x)) - (Tᵀ *ᵥ z) ⬝ᵥ x) + 1 / 2 * (z ⬝ᵥ z) := by
    change 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x)) + 1 / 2 *
        (∑ y, ((T *ᵥ x) y - z y) ^ 2) = _
    rw [square_noise]
    simp only [A, Matrix.add_mulVec, dotProduct_add]
    ring
  obtain ⟨hd, hl⟩ := hquad (TorusSite (b * N)) A (Tᵀ *ᵥ z) hA
  refine ⟨?_, hA.inv.posSemidef, ?_⟩
  · change HasGibbsDensity (conditionalPotential b (fun u => 1 / 2 * (u ⬝ᵥ (C⁻¹ *ᵥ u))) z)
    rw [funext he]
    simp only [hasGibbsDensity_iff_integrable] at hd ⊢
    simpa only [neg_add, Real.exp_add] using hd.mul_const (Real.exp (-(1 / 2 * (z ⬝ᵥ z))))
  change gibbsLaw (conditionalPotential b (fun u => 1 / 2 * (u ⬝ᵥ (C⁻¹ *ᵥ u))) z) = _
  rw [funext he, gibbs_add_const, hl]
  simp only [refJ, refGamma, ← Matrix.mulVec_mulVec, A, T, C]

private theorem realMoment {m V a : ℝ} {v : ℝ≥0}
    (hv : (v : ℝ) ≤ V) (ha : 0 ≤ a) :
    Integrable (fun x => Real.exp (a * |x|)) (gaussianReal m v) ∧
      (∫ x, Real.exp (a * |x|) ∂gaussianReal m v) ≤
        (2 * Real.exp (V * a ^ 2 / 2)) * Real.exp (a * |m|) := by
  have hp := integrable_exp_mul_gaussianReal (μ := m) (v := v) a
  have hn := integrable_exp_mul_gaussianReal (μ := m) (v := v) (-a)
  have hpt (x : ℝ) : Real.exp (a * |x|) ≤ Real.exp (a * x) + Real.exp (-a * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hi : Integrable (fun x => Real.exp (a * |x|)) (gaussianReal m v) :=
    (hp.add hn).mono' (by fun_prop) (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Pi.add_apply, abs_of_pos (Real.exp_pos _)] using hpt x)
  refine ⟨hi, (integral_mono hi (hp.add hn) hpt).trans ?_⟩
  simp only [Pi.add_apply, integral_add hp hn]
  change mgf id (gaussianReal m v) a + mgf id (gaussianReal m v) (-a) ≤ _
  rw [mgf_id_gaussianReal]
  have he (t : ℝ) (ht : m * t ≤ a * |m|) (hs : t ^ 2 = a ^ 2) :
      Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) ≤
        Real.exp (V * a ^ 2 / 2) * Real.exp (a * |m|) := by
    rw [← Real.exp_add, hs]
    have h := mul_le_mul_of_nonneg_right hv (sq_nonneg a)
    exact Real.exp_le_exp.mpr (by linarith only [h, ht])
  have h₁ := he a (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_abs_self m) ha) rfl
  have h₂ := he (-a) (by
    calc
      m * -a = a * -m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_abs m) ha) (neg_sq a)
  linarith only [h₁, h₂]

/-- Two units of row mass are enough to halve the growth in the coarse field. -/
public theorem siteMoment {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (J : Matrix X Y ℝ) (G : Matrix X X ℝ) (z : Y → ℝ) (x : X) {a V : ℝ}
    (hG : G.PosSemidef) (hv : G x x ≤ V) (ha : 0 ≤ a)
    (hrow : ∑ y, 2 * |J x y| ≤ 1) :
    let μ := (multivariateGaussian (WithLp.toLp 2 (J *ᵥ z)) G).map WithLp.ofLp
    Integrable (fun φ => Real.exp (a * |φ x|)) μ ∧
      (∫ φ, Real.exp (a * |φ x|) ∂μ) ≤
        (2 * Real.exp (V * a ^ 2 / 2)) *
          (1 + ∑ y, (2 * |J x y|) * Real.exp ((a / 2) * |z y|)) := by
  intro μ
  let μ₀ := multivariateGaussian (WithLp.toLp 2 (J *ᵥ z)) G
  let v := (G x x).toNNReal
  let m := (J *ᵥ z) x
  have hmp : MeasurePreserving (fun φ : X → ℝ => φ x) μ (gaussianReal m v) := by
    have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := by fun_prop
    refine ⟨measurable_pi_apply x, ?_⟩
    rw [show μ = μ₀.map WithLp.ofLp from rfl, Measure.map_map (measurable_pi_apply x) hm]
    exact (measurePreserving_eval_multivariateGaussian hG (i := x)).map_eq
  have hv' : (v : ℝ) ≤ V := by rwa [Real.coe_toNNReal _ (hG.diag_nonneg)]
  obtain ⟨hi, hb⟩ := realMoment hv' ha (m := m)
  refine ⟨hmp.integrable_comp_of_integrable hi, ?_⟩
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let w (y : Y) := 2 * |J x y|
  let p (y : Y) := (a / 2) * |z y|
  have hm : a * |m| ≤ ∑ y, w y * p y := by
    change a * |∑ y, J x y * z y| ≤ _
    calc
      _ ≤ a * ∑ y, |J x y * z y| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) ha
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by rw [abs_mul]; dsimp only [w, p]; ring
  have hj := (convexOn_exp).map_add_sum_le
    (t := (univ : Finset Y)) (w := w) (p := p) (v := 1 - ∑ y, w y) (q := 0)
    (fun y _ => by dsimp [w]; positivity) (sub_add_cancel _ _)
    (fun _ _ => Set.mem_univ _) (sub_nonneg.mpr hrow) (Set.mem_univ _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hj
  refine (Real.exp_le_exp.mpr hm).trans (hj.trans ?_)
  have hw : 0 ≤ ∑ y, w y := sum_nonneg fun y _ => by dsimp [w]; positivity
  linarith only [hw]

end Phi44.Proofs.JContract
