module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Proofs.S1011.Block.Cells
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Kernel estimates for the comparison at line 3791

The asymptotic error at a far cell can be bounded by an inverse cube,
using one power of its distance to absorb one power of the mesh width.
-/

noncomputable section

open Set WithLp

namespace Phi44.Proofs.BlockCells

private abbrev Point := Fin 4 → ℝ

/-- The smoothed infinite-lattice Green function of line 3787. -/
@[expose] public def smoothedGreen (x : Site) : ℝ :=
  latticeGreen x - if x = 0 then (64 : ℝ)⁻¹ else 0

/-- The continuum kernel in line 155. -/
@[expose] public def continuumKernel (v : Fin 4 → ℝ) : ℝ :=
  (4 * Real.pi ^ 2 * euclidNorm v ^ 2)⁻¹

private def coord (x : Site) : Point := fun i => x i

private theorem euclid_eq_norm (x : Point) :
    euclidNorm x = ‖(toLp 2 x : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [euclidNorm, Real.norm_eq_abs, sq_abs]

private theorem euclid_nonneg (x : Point) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

private theorem euclid_low (x : Point) : ‖x‖ ≤ euclidNorm x := by
  rw [euclid_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => PiLp.norm_apply_le (toLp 2 x) i

private theorem euclid_high (x : Point) : euclidNorm x ≤ 2 * ‖x‖ := by
  have h (i : Fin 4) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
  have hsum : ∑ i, x i ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin 4, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
      _ = _ := by norm_num
  apply (sq_le_sq₀ (euclid_nonneg _) (by positivity)).mp
  rw [euclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  nlinarith only [hsum]

private theorem euclid_dist (x y : Point) :
    |euclidNorm x - euclidNorm y| ≤ euclidNorm (x - y) := by
  simp only [euclid_eq_norm, toLp_sub]
  exact abs_norm_sub_norm_le _ _

private theorem scaled_norm {r : ℝ} (hr : 0 < r) (x : Site) :
    euclidNorm (fun i => (x i : ℝ) / r) = siteNorm x / r := by
  apply (sq_eq_sq₀ (euclid_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hr.le)).mp
  have hs : 0 ≤ ∑ i : Fin 4, (x i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (√(∑ i : Fin 4, ((x i : ℝ) / r) ^ 2)) ^ 2 =
    (√(∑ i : Fin 4, (x i : ℝ) ^ 2) / r) ^ 2
  rw [div_pow, Real.sq_sqrt hs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [div_pow, Finset.sum_div]

private theorem siteNorm_one_le {x : Site} (hx : x ≠ 0) : 1 ≤ siteNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : (x i : ℤ) ≠ 0 := hi
  have h : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast Int.one_le_abs hi'
  exact h.trans ((pi_norm_le_iff_of_nonneg (euclid_nonneg (coord x))).1
    (euclid_low (coord x)) i)

/-- The inverse-square bound also holds in the maximum norm. -/
public theorem continuumKernel_le (z : Fin 4 → ℝ) :
    continuumKernel z ≤ (4 * Real.pi ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹ := by
  by_cases hz : z = 0
  · subst z
    simp [continuumKernel, euclidNorm]
  rw [continuumKernel, mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (norm_pos_iff.mpr hz) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (euclid_low z) 2)) (by positivity)

/-- The smoothed Green function is bounded everywhere and decays off the origin. -/
public theorem smoothedGreen_bound (h : LatticeGreen.asymptotics.Stmt) :
    ∃ C > (0 : ℝ), (∀ x, |smoothedGreen x| ≤ C) ∧
      ∀ x ≠ 0, |smoothedGreen x| ≤ C / siteNorm x ^ 2 := by
  obtain ⟨A, hA⟩ := h
  let K := (4 * Real.pi ^ 2)⁻¹
  let C := |A| + K + |smoothedGreen 0| + 1
  have hC : 0 < C := by unfold C K; positivity
  have hd (x : Site) (hx : x ≠ 0) : |smoothedGreen x| ≤ C / siteNorm x ^ 2 := by
    have h1 := siteNorm_one_le hx
    have h2 : (1 : ℝ) ≤ siteNorm x ^ 2 := by nlinarith only [h1]
    have hA' := (hA x hx).trans (div_le_div_of_nonneg_right (le_abs_self A) (by positivity))
    have hA'' : |A| / siteNorm x ^ 4 ≤ |A| / siteNorm x ^ 2 := by
      apply div_le_div_of_nonneg_left (abs_nonneg A) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ siteNorm x ^ 2 by positivity)]
    rw [smoothedGreen, ite_eq_right hx, sub_zero]
    calc
      |latticeGreen x| ≤
          |latticeGreen x - (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹| +
            ((4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹) := by
        have h := abs_add_le (latticeGreen x - (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹)
          ((4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹)
        rwa [sub_add_cancel, abs_of_nonneg (show 0 ≤ (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹ by positivity)] at h
      _ ≤ (|A| + K) / siteNorm x ^ 2 := by
        rw [add_div]
        have he : (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹ = K / siteNorm x ^ 2 := by
          rw [mul_inv, div_eq_mul_inv]
        exact add_le_add (hA'.trans hA'') he.le
      _ ≤ C / siteNorm x ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold C
        linarith only [abs_nonneg (smoothedGreen 0)]
  refine ⟨C, hC, fun x => ?_, hd⟩
  by_cases hx : x = 0
  · subst x
    unfold C K
    have hK : 0 ≤ (4 * Real.pi ^ 2)⁻¹ := by positivity
    linarith only [hK, abs_nonneg A]
  · have hh := siteNorm_one_le hx
    exact (hd x hx).trans (div_le_self hC.le (by nlinarith only [hh]))

private theorem displacement_error {s : ℝ} (hs : 0 < s) (u y : Point) :
    ‖(fun i => ((blockCellSite s u - blockCellSite s y) i : ℝ) / s) - (u - y)‖ ≤ s⁻¹ := by
  have hu := blockCell_center_dist hs u
  have hy := blockCell_center_dist hs y
  have he : (fun i => ((blockCellSite s u - blockCellSite s y) i : ℝ) / s) - (u - y) =
      (y - (fun i => (blockCellSite s y i : ℝ) / s)) -
        (u - (fun i => (blockCellSite s u i : ℝ) / s)) := by
    ext i
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h : 1 / (2 * s) + 1 / (2 * s) = s⁻¹ := by field_simp; norm_num
  rw [← h]
  exact add_le_add hy hu

private theorem invSquare_diff {a b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hhalf : b / 2 ≤ a) (htwo : a ≤ 2 * b) (herr : |a - b| ≤ 2 * d) :
    |(a ^ 2)⁻¹ - (b ^ 2)⁻¹| ≤ 24 * d / b ^ 3 := by
  have ha : 0 < a := by linarith only [hb, hhalf]
  have hfac : |(a ^ 2)⁻¹ - (b ^ 2)⁻¹| =
      |a - b| * (a + b) / (a ^ 2 * b ^ 2) := by
    rw [← one_div, ← one_div, div_sub_div _ _ (by positivity) (by positivity),
      one_mul, mul_one, show b ^ 2 - a ^ 2 = -(a - b) * (a + b) by ring,
      abs_div, abs_mul, abs_neg, abs_of_pos (add_pos ha hb),
      abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2)]
  rw [hfac]
  have hn := mul_le_mul herr (show a + b ≤ 3 * b by linarith only [htwo])
    (by positivity) (by positivity : 0 ≤ 2 * d)
  have he := pow_le_pow_left₀ (show 0 ≤ b / 2 by positivity) hhalf 2
  calc
    _ ≤ (2 * d * (3 * b)) / ((b / 2) ^ 2 * b ^ 2) :=
      div_le_div₀ (by positivity) hn (by positivity) (mul_le_mul_of_nonneg_right he (by positivity))
    _ = _ := by field_simp; ring

/-- On far cells the integrated error is bounded by an inverse cube in the displacement. -/
public theorem blockCell_far_error (h : LatticeGreen.asymptotics.Stmt) :
    ∃ C > (0 : ℝ), ∀ (s : ℝ) (u y : Fin 4 → ℝ), 0 < s → 4 * s⁻¹ < ‖u - y‖ →
      |s ^ 2 * smoothedGreen (blockCellSite s u - blockCellSite s y) -
        continuumKernel (u - y)| ≤ C * s⁻¹ / ‖u - y‖ ^ 3 := by
  obtain ⟨A, hA⟩ := h
  let K := (4 * Real.pi ^ 2)⁻¹
  refine ⟨16 * |A| + 24 * K + 1, by unfold K; positivity, ?_⟩
  intro s u y hs hfar
  let z := blockCellSite s u - blockCellSite s y
  let v : Point := fun i => (z i : ℝ) / s
  let a := euclidNorm v
  let b := euclidNorm (u - y)
  let d := s⁻¹
  let R := ‖u - y‖
  change 4 * d < R at hfar
  have hd : 0 < d := inv_pos.mpr hs
  have hR : 0 < R := (by positivity : 0 < 4 * d).trans hfar
  have hRb : R ≤ b := euclid_low _
  have hb : 0 < b := hR.trans_le hRb
  have hab : |a - b| ≤ 2 * d := (euclid_dist _ _).trans
    ((euclid_high _).trans (mul_le_mul_of_nonneg_left (displacement_error hs u y) (by norm_num)))
  have hh := abs_le.mp hab
  have ha : b / 2 ≤ a := by linarith only [hfar, hRb, hh.1]
  have ha' : a ≤ 2 * b := by linarith only [hfar, hd, hRb, hh.2]
  have ha₀ : 0 < a := by linarith only [ha, hb]
  have hz : z ≠ 0 := by
    intro he
    have hzero : a = 0 := by simp [a, v, he, euclidNorm]
    exact ha₀.ne' hzero
  have hscale : a = siteNorm z / s := scaled_norm hs z
  have hsite : 0 < siteNorm z := by linarith only [((lt_div_iff₀ hs).mp (hscale ▸ ha₀))]
  have herror : |s ^ 2 * smoothedGreen z - K * (a ^ 2)⁻¹| ≤ |A| * d ^ 2 / a ^ 4 := by
    have he : K * (a ^ 2)⁻¹ = s ^ 2 * (4 * Real.pi ^ 2 * siteNorm z ^ 2)⁻¹ := by
      rw [hscale]
      unfold K
      field_simp [Real.pi_ne_zero, hsite.ne', hs.ne']
    rw [he, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), smoothedGreen, ite_eq_right hz, sub_zero]
    refine (mul_le_mul_of_nonneg_left ((hA z hz).trans (div_le_div_of_nonneg_right (le_abs_self A)
      (by positivity))) (sq_nonneg _)).trans_eq ?_
    rw [hscale]
    unfold d
    field_simp [hsite.ne', hs.ne']
  have hscale_err : |A| * d ^ 2 / a ^ 4 ≤ 16 * |A| * d / R ^ 3 := by
    have hRa : R / 2 ≤ a := by linarith only [hRb, ha]
    have hpow := pow_le_pow_left₀ (show 0 ≤ R / 2 by positivity) hRa 4
    calc
      _ ≤ |A| * d ^ 2 / (R / 2) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ |A| * (d * R) / (R / 2) ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        gcongr
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith only [hfar, hd]) hd.le
      _ = _ := by field_simp; ring
  have hcont : |K * (a ^ 2)⁻¹ - continuumKernel (u - y)| ≤ 24 * K * d / R ^ 3 := by
    rw [continuumKernel, mul_inv, ← show K = (4 * Real.pi ^ 2)⁻¹ from rfl, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ K by unfold K; positivity)]
    change K * |(a ^ 2)⁻¹ - (b ^ 2)⁻¹| ≤ _
    have hb' := pow_le_pow_left₀ hR.le hRb 3
    calc
      _ ≤ K * (24 * d / b ^ 3) :=
        mul_le_mul_of_nonneg_left (invSquare_diff hb hd.le ha ha' hab) (by unfold K; positivity)
      _ = 24 * K * d / b ^ 3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by unfold K; positivity) (by positivity) hb'
  calc
    _ ≤ |s ^ 2 * smoothedGreen z - K * (a ^ 2)⁻¹| +
        |K * (a ^ 2)⁻¹ - continuumKernel (u - y)| := abs_sub_le _ _ _
    _ ≤ 16 * |A| * d / R ^ 3 + 24 * K * d / R ^ 3 :=
      add_le_add (herror.trans hscale_err) hcont
    _ ≤ _ := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le) (by positivity)

/-- The rescaled lattice kernel decays quadratically far from the unit cube. -/
public theorem blockCell_far_decay (h : LatticeGreen.asymptotics.Stmt) :
    ∃ C > (0 : ℝ), ∀ (s : ℝ) (u y : Fin 4 → ℝ), 1 ≤ s → 4 ≤ ‖u‖ → ‖y‖ ≤ 1 / 2 →
      |s ^ 2 * smoothedGreen (blockCellSite s u - blockCellSite s y)| ≤
        C * ((1 + ‖u‖) ^ 2)⁻¹ := by
  obtain ⟨C, hC, _, htail⟩ := smoothedGreen_bound h
  refine ⟨16 * C, by positivity, ?_⟩
  intro s u y hs hu hy
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let z := blockCellSite s u - blockCellSite s y
  let v : Point := fun i => (z i : ℝ) / s
  have hd : (1 + ‖u‖) / 4 ≤ euclidNorm v := by
    have h₁ := norm_add_le (u - y) y
    rw [sub_add_cancel] at h₁
    have h₂ := norm_sub_norm_le (u - y) v
    rw [norm_sub_rev (u - y) v] at h₂
    have h₃ : ‖v - (u - y)‖ ≤ s⁻¹ := displacement_error hs₀ u y
    linarith only [h₁, h₂, h₃, hu, hy, inv_le_one_of_one_le₀ hs, euclid_low v]
  have hpos : 0 < euclidNorm v := (by positivity : 0 < (1 + ‖u‖) / 4).trans_le hd
  have hz : z ≠ 0 := by
    intro he
    have hzero : euclidNorm v = 0 := by simp [v, he, euclidNorm]
    exact hpos.ne' hzero
  have hscale : euclidNorm v = siteNorm z / s := scaled_norm hs₀ z
  have hsite : 0 < siteNorm z := by linarith only [((lt_div_iff₀ hs₀).mp (hscale ▸ hpos))]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ s ^ 2 * (C / siteNorm z ^ 2) := mul_le_mul_of_nonneg_left (htail z hz) (sq_nonneg _)
    _ = C / euclidNorm v ^ 2 := by rw [hscale]; field_simp
    _ ≤ C / (((1 + ‖u‖) / 4) ^ 2) :=
      div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)
    _ = _ := by field_simp; norm_num

end Phi44.Proofs.BlockCells
