module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.Foundations.Fnd.Walk.GreenComparison
import Phi44.Proofs.Foundations.Fnd.Walk.GreenSlice
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Four-dimensional lattice Green function asymptotics

Slice along a coordinate of maximal absolute site value and integrate the
three-dimensional comparison bound to obtain paper equation `e.G0asym`.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace

namespace Phi44.Proofs

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

private theorem green_radial_error_integrable {m : ℝ} (hm : 0 < m) :
    Integrable (fun p : E₃ => (2 * ‖p‖ + m * ‖p‖ ^ 2) * exp (-(m / 10) * ‖p‖)) := by
  let f (r : ℝ) := (2 * r + m * r ^ 2) * exp (-(m / 10) * r)
  rw [integrable_fun_norm_addHaar volume (f := f)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
  have h₃ := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3) (b := m / 10)
    (by norm_num) one_pos (by positivity)).const_mul 2
  have h₄ := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 4) (b := m / 10)
    (by norm_num) one_pos (by positivity)).const_mul m
  apply (integrableOn_congr_fun _ measurableSet_Ioi).mp (h₃.add h₄)
  intro r _
  simp only [Pi.add_apply, Real.rpow_one, Real.rpow_ofNat, f]
  ring

private theorem green_radial_error_integral :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℝ, 0 < m →
      let f (p : E₃) := (2 * ‖p‖ + m * ‖p‖ ^ 2) * exp (-(m / 10) * ‖p‖)
      Integrable f ∧ (∫ p, f p) = D / m ^ 4 := by
  let V := (volume : Measure E₃).real (Metric.ball 0 1)
  let J (r : ℝ) := r ^ 2 * ((2 * r + r ^ 2) * exp (-(1 / 10) * r))
  let D := 3 * V * ∫ r in Ioi (0 : ℝ), J r
  have hD : 0 ≤ D := by
    refine mul_nonneg (by positivity) ?_
    apply setIntegral_nonneg measurableSet_Ioi
    intro r (hr : 0 < r)
    dsimp only [J]
    positivity
  refine ⟨D, hD, fun m hm => ?_⟩
  let f (r : ℝ) := (2 * r + m * r ^ 2) * exp (-(m / 10) * r)
  refine ⟨green_radial_error_integrable hm, ?_⟩
  rw [integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hscale (r : ℝ) : r ^ 2 * f r = (m ^ 3)⁻¹ * J (m * r) := by
    have hex : -(m / 10) * r = -(1 / 10) * (m * r) := by ring
    dsimp only [f, J]
    rw [hex]
    field_simp [hm.ne']
  simp_rw [hscale]
  rw [integral_const_mul, integral_comp_mul_left_Ioi J 0 hm, mul_zero, smul_eq_mul]
  dsimp only [D, V]
  ring

private theorem green_continuum_tail {m r : ℝ} (hm : 0 ≤ m) (hr : 1 ≤ r) :
    exp (-m * r) / (2 * r) ≤ (2 * r + m * r ^ 2) * exp (-(m / 10) * r) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have h₁ : (2 * r)⁻¹ ≤ 2 * r + m * r ^ 2 := by
    apply (inv_le_one_of_one_le₀ (by linarith only [hr] : 1 ≤ 2 * r)).trans
    linarith only [hr, mul_nonneg hm (sq_nonneg r)]
  have h₂ : exp (-m * r) ≤ exp (-(m / 10) * r) := exp_le_exp.mpr (by
    linarith only [mul_nonneg hm hr₀.le])
  rw [div_eq_mul_inv, mul_comm (2 * r + m * r ^ 2)]
  exact mul_le_mul h₂ h₁ (inv_nonneg.mpr (by positivity)) (exp_nonneg _)

private theorem green_integrated_slice_error
    (x : Site) (i : Fin 4) (hi : 0 < |(x i : ℝ)|) :
    let m := |(x i : ℝ)|
    let y : E₃ := WithLp.toLp 2 (fun j => (x (i.succAbove j) : ℝ))
    |latticeGreen x - ((2 * π) ^ 3)⁻¹ * (2 * π / (m ^ 2 + ‖y‖ ^ 2))| ≤
      ((2 * π) ^ 3)⁻¹ * ∫ p : E₃, (2 * ‖p‖ + m * ‖p‖ ^ 2) * exp (-(m / 10) * ‖p‖) := by
  let m := |(x i : ℝ)|
  let y : E₃ := WithLp.toLp 2 (fun j => (x (i.succAbove j) : ℝ))
  have hm : 0 < m := hi
  let B₃ : Set (Fin 3 → ℝ) := univ.pi fun _ => Ico (-π) π
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let B : Set E₃ := e.symm ⁻¹' B₃
  have hB : MeasurableSet B := e.symm.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have he : e ⁻¹' B = B₃ := by
    rw [show B = e.symm ⁻¹' B₃ from rfl, ← preimage_comp]
    simp
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  let f (p : E₃) :=
    cos ⟪y, p⟫ * (exp (-(2 * arsinh (√(walkDispersion (WithLp.ofLp p)) / 2)) * m) /
      (2 * √(walkDispersion (WithLp.ofLp p)) * √(1 + walkDispersion (WithLp.ofLp p) / 4)))
  let F := B.indicator f
  let g (p : E₃) := cos ⟪y, p⟫ * (exp (-m * ‖p‖) / (2 * ‖p‖))
  have hF : Integrable F := by
    rw [integrable_indicator_iff hB, ← hmp.integrableOn_comp_preimage e.measurableEmbedding, he]
    simpa only [Function.comp_def, f, y, m, e, MeasurableEquiv.coe_toLp,
      WithLp.ofLp_toLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      using (latticeGreen_angular_slice x i).1
  have hLat : latticeGreen x = ((2 * π) ^ 3)⁻¹ * ∫ p, F p := by
    rw [← hmp.integral_comp e.measurableEmbedding F, show (fun p => F (e p)) =
      B₃.indicator (f ∘ e) by
        rw [← he]
        funext p
        rw [indicator_comp_right],
      integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
    simpa only [Function.comp_def, f, y, m, e, MeasurableEquiv.coe_toLp,
      WithLp.ofLp_toLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      using (latticeGreen_angular_slice x i).2
  have hg : Integrable g := by
    have hf : Continuous (fun p : E₃ => cos ⟪y, p⟫) :=
      continuous_cos.comp (continuous_const.inner continuous_id)
    have hme : Measurable (fun p : E₃ => exp (-m * ‖p‖) / (2 * ‖p‖)) :=
      (by fun_prop : Measurable (fun p : E₃ => exp (-m * ‖p‖))).div (by fun_prop)
    apply (greenContinuumSlice_integrable hm).mono' (hf.measurable.mul hme).aestronglyMeasurable
    filter_upwards with p
    have hn : 0 ≤ exp (-m * ‖p‖) / (2 * ‖p‖) := by positivity
    change ‖g p‖ ≤ _
    simpa only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
      using mul_le_of_le_one_left hn (abs_cos_le_one ⟪y, p⟫)
  have hdiff : ∀ᵐ p : E₃, ‖F p - g p‖ ≤ (2 * ‖p‖ + m * ‖p‖ ^ 2) * exp (-(m / 10) * ‖p‖) := by
    filter_upwards [Measure.ae_ne volume (0 : E₃)] with p hp₀
    by_cases hp : p ∈ B
    · have hp' := mem_univ_pi.mp (show WithLp.ofLp p ∈ B₃ from hp)
      rw [show F p = f p from indicator_of_mem hp _, Real.norm_eq_abs]
      dsimp only [f, g]
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
        (greenSlice_kernel_error p hp₀ (fun j => abs_le.mpr ⟨(hp' j).1, (hp' j).2.le⟩) hm.le)
    · have hr : 1 ≤ ‖p‖ := by
        by_contra! h
        apply hp
        change WithLp.ofLp p ∈ B₃
        apply mem_univ_pi.mpr
        intro j
        have h' : |p j| < π := (PiLp.norm_apply_le p j).trans_lt
          (h.trans (by linarith [two_le_pi]))
        exact ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2⟩
      rw [show F p = 0 from indicator_of_notMem hp _, zero_sub, norm_neg, Real.norm_eq_abs]
      dsimp only [g]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ exp (-m * ‖p‖) / (2 * ‖p‖))]
      exact (mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)).trans
        (green_continuum_tail hm.le hr)
  have hG := greenContinuumSlice_integral hm y
  change (∫ p, g p) = _ at hG
  change |latticeGreen x - ((2 * π) ^ 3)⁻¹ * (2 * π / (m ^ 2 + ‖y‖ ^ 2))| ≤ _
  rw [hLat, ← hG, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 * π) ^ 3)⁻¹),
    ← integral_sub hF hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact norm_integral_le_of_norm_le (green_radial_error_integrable hm) hdiff

/-- The Green function asymptotic in paper equation `e.G0asym`. -/
public theorem latticeGreenAsymptotics : LatticeGreen.asymptotics.Stmt := by
  obtain ⟨D, hD₀, hD⟩ := green_radial_error_integral
  let N := ((2 * π) ^ 3)⁻¹
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨16 * (N * D), fun x hx => ?_⟩
  let z : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun j => (x j : ℝ))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun j => |(x j : ℝ)|) Finset.univ_nonempty
  let m := |(x i : ℝ)|
  have hm : 0 < m := by
    by_contra! hm
    apply hx
    funext j
    have hj : (x j : ℝ) = 0 :=
      abs_eq_zero.mp (le_antisymm ((hi j (Finset.mem_univ _)).trans hm) (abs_nonneg _))
    exact_mod_cast hj
  let y : E₃ := WithLp.toLp 2 (fun j => (x (i.succAbove j) : ℝ))
  have hz : ‖z‖ ^ 2 = m ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq z, EuclideanSpace.real_norm_sq_eq y,
      Fin.sum_univ_succAbove _ i]
    exact (by simp [z, y, m, sq_abs])
  have hz₀ : 0 < ‖z‖ := by
    have h : 0 < ‖z‖ ^ 2 := hz ▸ (by positivity : 0 < m ^ 2 + ‖y‖ ^ 2)
    exact norm_pos_iff.mpr (fun he => by simp [he] at h)
  have hz_b : ‖z‖ ^ 2 ≤ 4 * m ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 4, m ^ 2 := Finset.sum_le_sum fun j _ =>
        sq_le_sq.mpr ((hi j (Finset.mem_univ _)).trans_eq (abs_of_nonneg hm.le).symm)
      _ = _ := by simp
  have hz₄ : ‖z‖ ^ 4 ≤ 16 * m ^ 4 := by
    calc
      _ = (‖z‖ ^ 2) ^ 2 := by ring
      _ ≤ (4 * m ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hz_b 2
      _ = _ := by ring
  have hnorm : N * (2 * π / (m ^ 2 + ‖y‖ ^ 2)) = 1 / (4 * π ^ 2 * ‖z‖ ^ 2) := by
    rw [← hz]
    dsimp only [N]
    field_simp [pi_ne_zero, hz₀.ne']
    ring
  have hnorm_z : siteNorm x = ‖z‖ := by
    rw [siteNorm, ← EuclideanSpace.real_norm_sq_eq z, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_z, ← one_div, ← hnorm]
  calc
    _ ≤ N * (D / m ^ 4) := (green_integrated_slice_error x i hm).trans_eq
      (congrArg (N * ·) (hD m hm).2)
    _ = (N * D) * (1 / m ^ 4) := by ring
    _ ≤ (N * D) * (16 / ‖z‖ ^ 4) := mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hz₄))
      (mul_nonneg hN hD₀)
    _ = _ := by ring

end Phi44.Proofs
