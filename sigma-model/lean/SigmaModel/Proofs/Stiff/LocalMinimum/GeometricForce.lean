module

public import SigmaModel.Proofs.Compact.Force.Decomposition

/-!
# Geometric terms in the force for ConditionalLocalMinimum
P2:L3122–3125, with the square completion of P2:L2532.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactForce ContinuousLinearMap
open scoped Matrix

noncomputable section

variable {g : Grid} {n : ℕ} {T : Config g.X n} {V : Config g.Y n} {φ : ℝ → ℝ}

/-- At zero the precision force only sees the radial prediction defect multiplied
by the chord between the two tangent planes. -/
theorem quadratic_origin {A : Matrix g.X g.X ℝ} {p : g.X → Amb n}
    (hA : A.transpose = A) (hp : ∀ y, p y = ‖p y‖ • (T y : Amb n))
    (x : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (ambientQuadratic A ∘ shiftedGraph T p) 0 (Pi.single x v)| ≤
      ∑ y, |A x y| * |‖p y‖ - 1| * ‖(T y : Amb n) - T x‖ := by
  classical
  have hz (y : g.X) : ‖(0 : TangentCoords T) y‖ < 1 := by simp
  rw [fderiv_comp 0 ((ambientQuadratic_smooth A).differentiable (by decide) _)
    ((shiftedGraph_smooth (p := p) 0 hz).differentiableAt (by decide)), comp_apply,
    shiftedGraph_first 0 hz, graph_single_velocity 0 hz]
  simp only [Pi.zero_apply, inner_zero_left, zero_div, zero_smul, sub_zero]
  rw [quadratic_first A hA, Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have he : shiftedGraph T p 0 y = (1 - ‖p y‖) • (T y : Amb n) := by
      change movingChart (T := T) 0 y - p y = _
      simp only [movingChart, Bg.spinGraphChart, Pi.zero_apply, norm_zero, zero_pow
        (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, one_smul, Submodule.coe_zero, add_zero]
      conv_lhs => rw [hp y]
      rw [sub_smul, one_smul]
    rw [he, real_inner_smul_right, abs_mul, abs_mul, abs_sub_comm 1, norm_sub_rev]
    calc
      _ = (|A x y| * |‖p y‖ - 1|) * |inner ℝ (v : Amb n) (T y : Amb n)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (tangent_inner_other x y v hv) (by positivity)
  · intro y _ hy
    simp [hy]
  · simp

/-- A single block contributes to the observation correction in a site direction. -/
theorem noise_origin {τ B M u : ℝ}
    (H : NoiseData g φ T V τ B) (hsmall : (B + 1) ^ 2 * τ ^ 2 ≤ 1 / 2)
    (hM : 0 ≤ M) (hcoef : ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 / 2 →
      ‖fderiv ℝ noiseCorrection z‖ ≤ M * ‖z‖)
    (x : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1)
    (hu : 0 ≤ u)
    (hclose : ∀ y, g.index y = g.index x →
      ‖(T y : Amb n) - (V (g.index x) : Amb n)‖ ≤ u) :
    |fderiv ℝ (noiseRemainder T φ V) 0 (Pi.single x v)| ≤ 4 * M * u ^ 3 := by
  classical
  let Y := g.index x
  let m := graphMean T φ Y
  let F (Y' : g.Y) := meanDefects (V Y' : Amb n) (graphMean T φ Y')
  have hm (y : g.Y) : ContDiffAt ℝ 2 (graphMean T φ y) 0 :=
    graphMean_smooth 0 (fun i => by simp) y
  have h0 (y : g.X) : ‖(0 : TangentCoords T) y‖ ≤ τ / 32 := by
    simp only [Pi.zero_apply, norm_zero]
    positivity [H.τ_pos]
  have hs (y : g.Y) : ‖F y 0‖ ≤ 1 / 2 :=
    (meanDefects_value H 0 h0 y).trans hsmall
  have hf (y : g.Y) : ContDiffAt ℝ 2 (F y) 0 := meanDefects_smooth _ _ _ (hm y)
  change |fderiv ℝ (fun z => ∑ y, (noiseCorrection ∘ F y) z) 0 (Pi.single x v)| ≤ _
  rw [fderiv_fun_sum (fun y _ => ((noiseCorrection_ball_smooth _ (hs y)).comp 0
    (hf y)).differentiableAt (by decide)), sum_apply, Finset.sum_eq_single Y]
  · rw [fderiv_comp 0 ((noiseCorrection_ball_smooth _ (hs Y)).differentiableAt (by decide))
      ((hf Y).differentiableAt (by decide)), comp_apply, ← Real.norm_eq_abs]
    have hm0 : m 0 = ∑ y, g.Q φ Y y • (T y : Amb n) := by
      simp [m, graphMean, meanMap_apply, movingChart, Bg.spinGraphChart]
    have hlin : ‖m 0 - (V Y : Amb n)‖ ≤ u := by
      have he : m 0 - (V Y : Amb n) =
          ∑ y, g.Q φ Y y • ((T y : Amb n) - (V Y : Amb n)) := by
        simp [hm0, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, H.row]
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ y, g.Q φ Y y * u := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Q_nonneg H.bump g Y y)]
          by_cases hy : g.index y = Y
          · exact mul_le_mul_of_nonneg_left (hclose y hy) (Q_nonneg H.bump g Y y)
          · rw [Q_support g φ Y y hy, zero_mul, zero_mul]
        _ = u := by rw [← Finset.sum_mul, H.row, one_mul]
    have hrad : |1 - ‖m 0‖ ^ 2| ≤ u ^ 2 := by
      have hnorm := graphMean_norm_le H 0 h0 Y
      have hrad' (y : g.X) :
          g.Q φ Y y * (1 - inner ℝ (T y : Amb n) (V Y : Amb n)) ≤
            g.Q φ Y y * (u ^ 2 / 2) := by
        by_cases hy : g.index y = Y
        · apply mul_le_mul_of_nonneg_left _ (Q_nonneg H.bump g Y y)
          linarith [inner_unit_sub (T y) (V Y),
            pow_le_pow_left₀ (norm_nonneg _) (hclose y hy) 2]
        · rw [Q_support g φ Y y hy, zero_mul, zero_mul]
      have hi : 1 - inner ℝ (m 0) (V Y : Amb n) ≤ u ^ 2 / 2 := by
        rw [hm0, sum_inner]
        simp_rw [real_inner_smul_left]
        have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hrad' y)
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, H.row,
          one_mul] at hh
        exact hh
      have hir := real_inner_le_norm (m 0) (V Y : Amb n)
      rw [show ‖(V Y : Amb n)‖ = 1 by simp, mul_one] at hir
      rw [abs_of_nonneg (by nlinarith [norm_nonneg (m 0)] : 0 ≤ 1 - ‖m 0‖ ^ 2)]
      nlinarith [sq_nonneg (1 - ‖m 0‖)]
    have hvalue : ‖F Y 0‖ ≤ u ^ 2 := by
      change ‖(1 - ‖m 0‖ ^ 2, ‖m 0 - (V Y : Amb n)‖ ^ 2 / 2)‖ ≤ _
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ‖m 0 - (V Y : Amb n)‖ ^ 2 / 2)]
      exact ⟨hrad, by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hlin 2]⟩
    have hder : ‖fderiv ℝ (F Y) 0 (Pi.single x v)‖ ≤ 4 * u := by
      change ‖fderiv ℝ (meanDefects (V Y : Amb n) m) 0 (Pi.single x v)‖ ≤ _
      rw [meanDefects_first _ (hm Y), graphMean_velocity 0 (fun i => by simp)]
      simp only [Pi.zero_apply, inner_zero_left, zero_div, zero_smul, sub_zero]
      let w : Amb n := g.Q φ Y x • (v : Amb n)
      have hw : ‖w‖ ≤ 1 := by
        rw [show ‖w‖ = g.Q φ Y x * ‖v‖ by
          simp [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Q_nonneg H.bump g Y x)]]
        simpa using mul_le_mul (Q_le_one H.bump g H.row Y x) hv (norm_nonneg _) zero_le_one
      have htv : inner ℝ (T x : Amb n) w = 0 := by
        rw [real_inner_comm, show inner ℝ w (T x : Amb n) =
          g.Q φ Y x * inner ℝ (v : Amb n) (T x : Amb n) by simp [w, real_inner_smul_left],
          tangent_inner_pole, mul_zero]
      have hl : ‖m 0 - (T x : Amb n)‖ ≤ 2 * u :=
        (norm_sub_le_norm_sub_add_norm_sub _ (V Y : Amb n) _).trans
          (by rw [norm_sub_rev (V Y : Amb n)]; linarith [hclose x rfl])
      have hI : |inner ℝ (m 0) w| ≤ 2 * u := by
        rw [← show inner ℝ (m 0 - (T x : Amb n)) w = inner ℝ (m 0) w by
          rw [inner_sub_left, htv, sub_zero]]
        exact (abs_real_inner_le_norm _ _).trans (by
          simpa using mul_le_mul hl hw (norm_nonneg _) (by positivity : 0 ≤ 2 * u))
      have hI' : |inner ℝ (m 0 - (V Y : Amb n)) w| ≤ u :=
        (abs_real_inner_le_norm _ _).trans (by
          simpa using mul_le_mul hlin hw (norm_nonneg _) hu)
      change ‖(-2 * inner ℝ (m 0) w, inner ℝ (m 0 - (V Y : Amb n)) w)‖ ≤ _
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      constructor
      · norm_num
        linarith
      · linarith
    refine (fderiv ℝ noiseCorrection (F Y 0)).le_opNorm _ |>.trans ?_
    have hh := mul_le_mul
      ((hcoef _ (hs Y)).trans (mul_le_mul_of_nonneg_left hvalue hM)) hder
      (norm_nonneg _) (by positivity)
    exact hh.trans_eq (by ring)
  · intro y _ hy
    rw [fderiv_comp 0 ((noiseCorrection_ball_smooth _ (hs y)).differentiableAt (by decide))
      ((hf y).differentiableAt (by decide)), comp_apply]
    change fderiv ℝ noiseCorrection (F y 0)
      (fderiv ℝ (meanDefects (V y : Amb n) (graphMean T φ y)) 0 (Pi.single x v)) = 0
    rw [meanDefects_first_zero 0 (fun i => by simp) y x v hy.symm, map_zero]
  · simp

end

end SigmaModel.ConditionalLocalMinimum
