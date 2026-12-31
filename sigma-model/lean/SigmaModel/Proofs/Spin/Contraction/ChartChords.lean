module

public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform chart chords for SpinCentredContraction

At L3445–L3448 the graph chart transfers the quadratic row weights to
chord weights. The clipping and graph constants are independent of the radius.
-/

public section

namespace SigmaModel.SpinContraction

open scoped RealInnerProductSpace NNReal

/-- Rescaling a fixed clip gives one Lipschitz constant for every positive clipping radius. -/
theorem radialClip_uniform_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ≥0, ∀ R : ℝ, 0 < R → LipschitzWith C (radialClip R : E → E) := by
  obtain ⟨B, hB, hb⟩ := radialClip_derivative_bounded (E := E) (R := 1) zero_lt_one
  let C : ℝ≥0 := ⟨B, hB⟩
  have h₁ : LipschitzWith C (radialClip 1 : E → E) :=
    lipschitzWith_of_nnnorm_fderiv_le ((radialClip_smooth zero_lt_one 1).differentiable (by simp))
      (fun x => hb x)
  refine ⟨C, fun R hR => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have he (x : E) : radialClip R x = R • radialClip 1 (R⁻¹ • x) := by
    simp only [radialClip, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_one,
      ← div_eq_inv_mul, smul_smul]
    congr 1
    field_simp
  rw [he x, he y, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
  have ht := h₁.dist_le_mul (R⁻¹ • x) (R⁻¹ • y)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at ht
  refine (mul_le_mul_of_nonneg_left ht hR.le).trans_eq ?_
  rw [dist_eq_norm]
  field_simp

/-- The graph height and the tangent vector each cost at most one chord. -/
theorem graph_chord_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e u v : E) (he : ‖e‖ = 1) (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖(√(1 - ‖u‖ ^ 2) • e + u) - (√(1 - ‖v‖ ^ 2) • e + v)‖ ≤ 2 * ‖u - v‖ := by
  let a := √(1 - ‖u‖ ^ 2)
  let b := √(1 - ‖v‖ ^ 2)
  have hua : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith only [hu, norm_nonneg u]
  have hvb : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith only [hv, norm_nonneg v]
  have ha : (1 : ℝ) / 2 ≤ a := (Real.le_sqrt (by norm_num) hua).2 (by
    nlinarith only [hu, norm_nonneg u])
  have hb : (1 : ℝ) / 2 ≤ b := (Real.le_sqrt (by norm_num) hvb).2 (by
    nlinarith only [hv, norm_nonneg v])
  have hdiff : |a - b| ≤ ‖u - v‖ := by
    have hprod : (a - b) * (a + b) = -(‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by
      rw [mul_comm (a - b), ← sq_sub_sq, show a ^ 2 = 1 - ‖u‖ ^ 2 from Real.sq_sqrt hua,
        show b ^ 2 = 1 - ‖v‖ ^ 2 from Real.sq_sqrt hvb]
      ring
    have h := congrArg abs hprod
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ a + b by linarith only [ha, hb]),
      abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))] at h
    calc
      _ ≤ |a - b| * (a + b) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := h
      _ ≤ |‖u‖ - ‖v‖| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)
      _ ≤ _ := abs_norm_sub_norm_le _ _
  change ‖(a • e + u) - (b • e + v)‖ ≤ _
  rw [show a • e + u - (b • e + v) = (a - b) • e + (u - v) by rw [sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  linarith only [hdiff]

/-- Scaled chart chords are controlled by differences of ambient samples. -/
theorem chart_chord_le {n : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Sph n) (g σ : ℝ), 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ x y : Amb n,
      let read := fun t : Amb n => (spinChartPoint e g σ
        (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
      ‖read x - read y‖ ≤ C * |g| * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := radialClip_uniform_lipschitz (E := Amb n)
  refine ⟨4 * C, by positivity, fun e g σ hσ hg x y => ?_⟩
  intro read
  let w (x : Amb n) : Amb n := g • radialClip (σ ^ 20) (Bg.spinProj e x)
  have hw (x : Amb n) : ‖w x‖ ≤ 1 / 2 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (radialClip_norm_le (pow_pos hσ 20) _) (abs_nonneg _)).trans hg
  have hread (x : Amb n) : read x = √(1 - ‖w x‖ ^ 2) • (e : Amb n) + w x := by
    dsimp only [read]
    rw [chartPoint_eq_clipped_graph e hσ (hg.trans_lt (by norm_num))]
    rfl
  have hp : ‖Bg.spinProj e x - Bg.spinProj e y‖ ≤ 2 * ‖x - y‖ := by
    have he : ‖(e : Amb n)‖ = 1 := by simp
    have h : Bg.spinProj e x - Bg.spinProj e y =
        (x - y) - inner ℝ (e : Amb n) (x - y) • (e : Amb n) := by
      rw [Bg.spinProj, Bg.spinProj, inner_sub_right, sub_smul]
      abel
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, two_mul]
    have hb := abs_real_inner_le_norm (e : Amb n) (x - y)
    rw [he, one_mul] at hb
    exact add_le_add_right hb _
  rw [hread, hread]
  refine (graph_chord_le (e : Amb n) _ _ (by simp) (hw x) (hw y)).trans ?_
  have h := (hC (σ ^ 20) (pow_pos hσ 20)).dist_le_mul (Bg.spinProj e x) (Bg.spinProj e y)
  simp only [dist_eq_norm] at h
  dsimp only [w]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 2 * (|g| * ((C : ℝ) * ‖Bg.spinProj e x - Bg.spinProj e y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by norm_num)
    _ ≤ 2 * (|g| * ((C : ℝ) * (2 * ‖x - y‖))) := by gcongr
    _ = _ := by ring

end SigmaModel.SpinContraction
