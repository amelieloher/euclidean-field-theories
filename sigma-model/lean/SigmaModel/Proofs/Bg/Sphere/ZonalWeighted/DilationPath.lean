module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Paths in the patch used by the dilation Taylor expansion (L3282–L3285)
-/

@[expose] public section

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n : ℕ}

def graphPath (e : Sph n) (y : Amb n) (s : ℝ) : Amb n :=
  Real.sqrt (1 - s ^ 2 * ‖y‖ ^ 2) • (e : Amb n) + s • y

theorem graphPath_eq_graph (e : Sph n) (y : Amb n) (s : ℝ) :
    graphPath e y s = graph e (s • y) := by
  simp [graphPath, graph, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

@[simp] theorem graphPath_zero (e : Sph n) (y : Amb n) :
    graphPath e y 0 = (e : Amb n) := by simp [graphPath]

theorem graphPath_radicand_pos {y : Amb n} (hy : ‖y‖ ≤ 1)
    {s : ℝ} (hs : |s| < 1) : 0 < 1 - s ^ 2 * ‖y‖ ^ 2 := by
  have hs' : s ^ 2 < 1 := by
    have h := abs_lt.mp hs
    nlinarith [mul_pos (show 0 < 1 - s by linarith) (show 0 < 1 + s by linarith)]
  have hy' : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 - ‖y‖ ^ 2 by linarith)]

theorem graphPath_contDiffAt (e : Sph n) {y : Amb n} (hy : ‖y‖ ≤ 1)
    {s : ℝ} (hs : |s| < 1) (k : WithTop ENat) : ContDiffAt ℝ k (graphPath e y) s := by
  have h : ContDiffAt ℝ k (fun a : ℝ => 1 - a ^ 2 * ‖y‖ ^ 2) s := by fun_prop
  exact (((Real.contDiffAt_sqrt (graphPath_radicand_pos hy hs).ne').comp s h).smul
    (contDiffAt_const (c := (e : Amb n)))).add
      (contDiffAt_id.smul (contDiffAt_const (c := y)))

theorem graphPath_norm (e : Sph n) {y : Amb n} (hy : ‖y‖ ≤ 1)
    (horth : height e y = 0) {s : ℝ} (hs : |s| ≤ 1) : ‖graphPath e y s‖ = 1 := by
  rw [graphPath_eq_graph]
  apply graph_norm e
  · simp [height_smul, horth]
  · rw [norm_smul, Real.norm_eq_abs]
    calc
      |s| * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg y)
      _ ≤ 1 := by simpa using hy

theorem graphPath_chord (e : Sph n) {y : Amb n} (hy : ‖y‖ ≤ 1)
    (horth : height e y = 0) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    ‖graphPath e y s - (e : Amb n)‖ ≤ 2 * s := by
  let q : Sph n := ⟨graphPath e y s, by
    simp [graphPath_norm e hy horth (by rw [abs_of_nonneg hs]; linarith)]⟩
  have hq : height e q = Real.sqrt (1 - s ^ 2 * ‖y‖ ^ 2) := by
    simp [q, graphPath, height_add, height_smul, horth]
  have hsq : 0 ≤ 1 - s ^ 2 * ‖y‖ ^ 2 :=
    (graphPath_radicand_pos hy (by rw [abs_of_nonneg hs]; linarith)).le
  have hroot : 1 - s ^ 2 * ‖y‖ ^ 2 ≤ Real.sqrt (1 - s ^ 2 * ‖y‖ ^ 2) := by
    have hroot0 := Real.sqrt_nonneg (1 - s ^ 2 * ‖y‖ ^ 2)
    have hroot1 : Real.sqrt (1 - s ^ 2 * ‖y‖ ^ 2) ≤ 1 := by
      calc
        _ ≤ Real.sqrt (1 : ℝ) :=
          Real.sqrt_le_sqrt (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        _ = _ := Real.sqrt_one
    nlinarith [Real.sq_sqrt hsq,
      mul_nonneg hroot0 (sub_nonneg.mpr hroot1)]
  have hd := dist_sq_sph e q
  rw [hq, dist_comm e q] at hd
  change ‖graphPath e y s - (e : Amb n)‖ ^ 2 = _ at hd
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  nlinarith [norm_nonneg (graphPath e y s - (e : Amb n)),
    mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hy2)]

theorem halfSpinGenerator_skew (e : Sph n) (y : Amb n) :
    SpinSkew ((1 / 2 : ℝ) • spinGenerator (e : Amb n) y) := by
  intro u v
  simp only [spinGenerator, smul_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm u (e : Amb n), real_inner_comm u y]
  ring

theorem halfSpinGenerator_norm (e : Sph n) {y : Amb n} (hy : ‖y‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • spinGenerator (e : Amb n) y‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  have hu₁ := abs_real_inner_le_norm (e : Amb n) u
  have hu₂ := abs_real_inner_le_norm y u
  have hu₁' : |inner ℝ (e : Amb n) u| ≤ ‖u‖ := by simpa using hu₁
  have hu₂' : |inner ℝ y u| ≤ ‖u‖ := hu₂.trans <| by
    simpa using mul_le_mul_of_nonneg_right hy (norm_nonneg u)
  rw [smul_apply, norm_smul, spinGenerator]
  simp only [Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2),
    sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg (inner ℝ (e : Amb n) u))]

def graphSpeed (y : Amb n) (s : ℝ) : ℝ :=
  2 / Real.sqrt (1 - s ^ 2 * ‖y‖ ^ 2)

theorem hasDerivAt_graphPath (e : Sph n) {y : Amb n} (hy : ‖y‖ ≤ 1)
    (horth : height e y = 0) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (graphPath e y)
      (graphSpeed y s • ((1 / 2 : ℝ) • spinGenerator (e : Amb n) y) (graphPath e y s)) s := by
  let a := Real.sqrt (1 - s ^ 2 * ‖y‖ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 (graphPath_radicand_pos hy hs)
  have h₁ : HasDerivAt (fun z : ℝ => 1 - z ^ 2 * ‖y‖ ^ 2) (-(2 * s * ‖y‖ ^ 2)) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub
      (((hasDerivAt_id s).pow 2).mul_const (‖y‖ ^ 2)) using 1
    · rfl
    · simp
  have h₂ : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2 * ‖y‖ ^ 2))
      (-(s * ‖y‖ ^ 2) / a) s := by
    convert h₁.sqrt (graphPath_radicand_pos hy hs).ne' using 1
    change -(s * ‖y‖ ^ 2) / a = _ / (2 * a)
    field_simp [ha.ne']
  have h₃ : HasDerivAt (graphPath e y) ((-(s * ‖y‖ ^ 2) / a) • (e : Amb n) + y) s := by
    have hh := (h₂.smul_const (e : Amb n)).add ((hasDerivAt_id s).smul_const y)
    have heq : ((fun z : ℝ => Real.sqrt (1 - z ^ 2 * ‖y‖ ^ 2) • (e : Amb n)) +
        fun z => id z • y) = graphPath e y := by funext z; rfl
    rwa [heq, one_smul] at hh
  apply h₃.congr_deriv
  symm
  have he : inner ℝ (e : Amb n) (graphPath e y s) = a := by
    change height e (graphPath e y s) = a
    simp [graphPath, a, height_add, height_smul, horth]
  have hy' : inner ℝ y (graphPath e y s) = s * ‖y‖ ^ 2 := by
    have ho : inner ℝ y (e : Amb n) = 0 := by
      rw [real_inner_comm]; exact horth
    simp [graphPath, inner_add_right, real_inner_smul_right, ho]
  simp only [spinGenerator, smul_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he, hy', graphSpeed,
    smul_smul, smul_sub, ← mul_assoc]
  change ((2 / a * (1 / 2)) * a) • y -
    (2 / a * (1 / 2) * s * ‖y‖ ^ 2) • (e : Amb n) = _
  rw [show (2 / a * (1 / 2)) * a = 1 by field_simp [ha.ne'],
    show 2 / a * (1 / 2) * s * ‖y‖ ^ 2 = s * ‖y‖ ^ 2 / a by ring,
    one_smul, neg_div, neg_smul]
  abel

end

end SigmaModel.Bg.ZonalWeighted
