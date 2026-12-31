module

public import KPZ.Proofs.DiskProblem.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The ground state identity for smooth variations

Testing the equation against the square of a variation divided by the positive
solution gives the homogeneous part of the proof of Proposition 5.4.
Poincaré's inequality gives coercivity of this form in the disk jet norm.
-/

open Filter Laplacian MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace KPZ.DiskProblem

public noncomputable section

/-- All continuous integrands on the plane are integrable against disk volume. -/
theorem integrable_disk_of_continuous {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) : Integrable f diskVolume :=
  IntegrableOn.mono_set
    (hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : Plane) 1))
    ball_subset_closedBall

private theorem div_mem_smoothDiskVariations {h χ : Plane → ℝ} (hh : h ∈ smoothDiskVariations)
    (hχ : ContDiff ℝ ∞ χ) (hpos : ∀ x : Plane, ‖x‖ < 1 → 0 < χ x) :
    (fun x => h x / χ x) ∈ smoothDiskVariations := by
  have hsub : Function.support (fun x => h x / χ x) ⊆ Function.support h := by
    intro x hx hz
    exact hx (by simp only [hz, zero_div])
  refine ⟨?_, (closure_mono hsub).trans hh.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport h
  · have hn : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hh.2 hx
    exact hh.1.contDiffAt.div hχ.contDiffAt (hpos x hn).ne'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have he : ∀ᶠ y in 𝓝 x, y ∈ (tsupport h)ᶜ := (isClosed_tsupport (f := h)).isOpen_compl.mem_nhds hx
    filter_upwards [he] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_div]

private theorem ratio_mul_eq {h χ : Plane → ℝ} (hh : h ∈ smoothDiskVariations)
    (hpos : ∀ x : Plane, ‖x‖ < 1 → 0 < χ x) :
    (fun x => χ x * (h x / χ x)) = h := by
  funext x
  by_cases hx : h x = 0
  · rw [hx, zero_div, mul_zero]
  · have hnx : ‖x‖ < 1 := by
      simpa only [mem_ball, dist_zero_right] using hh.2 (subset_closure hx)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hpos x hnx).ne']

private theorem ground_integrand {h g χ : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hχ : ContDiff ℝ ∞ χ) (hmul : (fun x => χ x * g x) = h) (w : Plane → ℝ) (x : Plane) :
    ‖gradient h x‖ ^ 2 - w x * h x ^ 2 =
      χ x ^ 2 * ‖gradient g x‖ ^ 2 +
        (⟪gradient χ x, gradient (fun y => χ y * (g y * g y)) x⟫ -
          w x * χ x * (χ x * (g x * g x))) := by
  have hdg := ((contDiff_infty.mp hg) 1).differentiable one_ne_zero x
  have hdχ := ((contDiff_infty.mp hχ) 1).differentiable one_ne_zero x
  have he : h x = χ x * g x := (congrFun hmul x).symm
  have hgrad : gradient h x = χ x • gradient g x + g x • gradient χ x :=
    (congrArg (fun f => gradient f x) hmul.symm).trans (diskGradient_mul hdχ hdg)
  have hdg₂ := ((contDiff_infty.mp (hg.mul hg)) 1).differentiable one_ne_zero x
  rw [hgrad, he, diskGradient_mul hdχ hdg₂, diskGradient_mul hdg hdg,
    norm_add_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (gradient χ x) (gradient g x)]
  ring

private theorem integrable_diskGradientNormSq {h : Plane → ℝ} (hh : ContDiff ℝ 1 h) :
    Integrable (fun x => ‖gradient h x‖ ^ 2) diskVolume :=
  integrable_disk_of_continuous ((continuous_diskGradient hh).norm.pow 2)

private theorem homogeneous_ground_identity {w χ h : Plane → ℝ} (hw : Continuous w)
    (hχ : ContDiff ℝ ∞ χ) (hh : h ∈ smoothDiskVariations)
    (hpos : ∀ x : Plane, ‖x‖ < 1 → 0 < χ x)
    (heq : ∀ x : Plane, ‖x‖ < 1 → Δ χ x + w x * χ x = 0) :
    (∫ x, (‖gradient h x‖ ^ 2 - w x * h x ^ 2) ∂diskVolume) =
      ∫ x, χ x ^ 2 * ‖gradient (fun y => h y / χ y) x‖ ^ 2 ∂diskVolume := by
  let g (x : Plane) := h x / χ x
  let ψ (x : Plane) := χ x * (g x * g x)
  have hg : g ∈ smoothDiskVariations := div_mem_smoothDiskVariations hh hχ hpos
  have hψsub : Function.support ψ ⊆ Function.support g := by
    intro x hx hz
    exact hx (by simp only [ψ, hz, mul_zero])
  have hψ : ψ ∈ smoothDiskVariations :=
    ⟨hχ.mul (hg.1.mul hg.1), (closure_mono hψsub).trans hg.2⟩
  have hp := ground_integrand hg.1 hχ (ratio_mul_eq hh hpos) w
  simp_rw [hp]
  have hi (f : Plane → ℝ) (hf : Continuous f) := integrable_disk_of_continuous hf
  have hA : Integrable (fun x => χ x ^ 2 * ‖gradient g x‖ ^ 2) diskVolume :=
    hi _ ((hχ.continuous.pow 2).mul ((continuous_diskGradient ((contDiff_infty.mp hg.1) 1)).norm.pow 2))
  have hB : Integrable (fun x => ⟪gradient χ x, gradient ψ x⟫) diskVolume :=
    hi _ ((continuous_diskGradient ((contDiff_infty.mp hχ) 1)).inner
      (continuous_diskGradient ((contDiff_infty.mp hψ.1) 1)))
  have hC : Integrable (fun x => w x * χ x * ψ x) diskVolume :=
    hi _ ((hw.mul hχ.continuous).mul hψ.1.continuous)
  rw [show (∫ x, χ x ^ 2 * ‖gradient g x‖ ^ 2 +
      (⟪gradient χ x, gradient ψ x⟫ - w x * χ x * ψ x) ∂diskVolume) =
    (∫ x, χ x ^ 2 * ‖gradient g x‖ ^ 2 ∂diskVolume) +
      (∫ x, ⟪gradient χ x, gradient ψ x⟫ - w x * χ x * ψ x ∂diskVolume) from
    integral_add hA (hB.sub hC)]
  rw [show (∫ x, ⟪gradient χ x, gradient ψ x⟫ - w x * χ x * ψ x ∂diskVolume) =
      (∫ x, ⟪gradient χ x, gradient ψ x⟫ ∂diskVolume) -
        (∫ x, w x * χ x * ψ x ∂diskVolume) from integral_sub hB hC]
  rw [integral_diskGradient_inner ((contDiff_infty.mp hχ) 2) hψ, ← integral_neg]
  have he : (∫ x, -(Δ χ x * ψ x) ∂diskVolume) = ∫ x, w x * χ x * ψ x ∂diskVolume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume)
      (isOpen_ball (x := (0 : Plane)) (ε := 1)).measurableSet] with x hx
    have hhx : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    rw [eq_neg_of_add_eq_zero_left (heq x hhx), neg_mul, neg_neg]
  rw [he, sub_self, add_zero]

private theorem norm_add_sq_le (a b : Plane) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
    (by nlinarith only [sq_nonneg (‖a‖ - ‖b‖)])

/-- Strict positivity of the homogeneous disk energy, quantified in both jet components. -/
theorem coercive_diskVariation {w χ : Plane → ℝ} (hw : Continuous w)
    (hχ : ContDiff ℝ ∞ χ) {m : ℝ} (hm : 0 < m)
    (hpos : ∀ x : Plane, ‖x‖ < 1 → m ≤ χ x)
    (heq : ∀ x : Plane, ‖x‖ < 1 → Δ χ x + w x * χ x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ h ∈ smoothDiskVariations,
      c * ((∫ x, (h x) ^ 2 ∂diskVolume) + ∫ x, ‖gradient h x‖ ^ 2 ∂diskVolume) ≤
        ∫ x, (‖gradient h x‖ ^ 2 - w x * h x ^ 2) ∂diskVolume := by
  have hχ₁ := (contDiff_infty.mp hχ) 1
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    hχ.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    (continuous_diskGradient hχ₁).continuousOn
  let M : ℝ := max 1 (max A B)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hM₂ : 0 < 5 * M ^ 2 := by positivity
  refine ⟨m ^ 2 / (5 * M ^ 2), div_pos (sq_pos_of_pos hm) hM₂, fun h hh => ?_⟩
  let g (x : Plane) := h x / χ x
  have hχpos (x : Plane) (hx : ‖x‖ < 1) := hm.trans_le (hpos x hx)
  have hg : g ∈ smoothDiskVariations := div_mem_smoothDiskVariations hh hχ hχpos
  have hg₁ := (contDiff_infty.mp hg.1) 1
  have hp := poincare_diskVariation hg
  have hmul : (fun x => χ x * g x) = h := ratio_mul_eq hh hχpos
  have hvalue (x : Plane) : h x = χ x * g x := (congrFun hmul x).symm
  have hgrad (x : Plane) : gradient h x = χ x • gradient g x + g x • gradient χ x :=
    (congrArg (fun f => gradient f x) hmul.symm).trans
      (diskGradient_mul (hχ₁.differentiable one_ne_zero x) (hg₁.differentiable one_ne_zero x))
  have hgs (x : Plane) (hx : ‖x‖ < 1) : h x ^ 2 + ‖gradient h x‖ ^ 2 ≤
      M ^ 2 * (3 * g x ^ 2 + 2 * ‖gradient g x‖ ^ 2) := by
    have hx' : x ∈ closedBall (0 : Plane) 1 := by
      simpa [mem_closedBall, dist_zero_right] using hx.le
    have hχb := (hA x hx').trans ((le_max_left A B).trans (le_max_right 1 _))
    have hgradχb := (hB x hx').trans ((le_max_right A B).trans (le_max_right 1 _))
    have hχs : χ x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (χ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hχb 2
    have hgradχs := pow_le_pow_left₀ (norm_nonneg _) hgradχb 2
    rw [hvalue, mul_pow, hgrad]
    refine (add_le_add (mul_le_mul_of_nonneg_right hχs (sq_nonneg _))
      (norm_add_sq_le _ _)).trans ?_
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h₁ := mul_le_mul_of_nonneg_right hχs (sq_nonneg ‖gradient g x‖)
    have h₂ := mul_le_mul_of_nonneg_left hgradχs (sq_nonneg (g x))
    linarith only [h₁, h₂]
  have ih : Integrable (fun x => h x ^ 2) diskVolume :=
    integrable_disk_of_continuous (hh.1.continuous.pow 2)
  have ih' := integrable_diskGradientNormSq ((contDiff_infty.mp hh.1) 1)
  have ig : Integrable (fun x => g x ^ 2) diskVolume :=
    integrable_disk_of_continuous (hg.1.continuous.pow 2)
  have ig' := integrable_diskGradientNormSq hg₁
  have hi : (∫ x, h x ^ 2 + ‖gradient h x‖ ^ 2 ∂diskVolume) ≤
      ∫ x, M ^ 2 * (3 * g x ^ 2 + 2 * ‖gradient g x‖ ^ 2) ∂diskVolume := by
    apply integral_mono_ae (ih.add ih') (((ig.const_mul 3).add (ig'.const_mul 2)).const_mul _)
    filter_upwards [ae_restrict_mem (μ := volume)
      (isOpen_ball (x := (0 : Plane)) (ε := 1)).measurableSet] with x hx
    exact hgs x (by simpa [mem_ball, dist_zero_right] using hx)
  rw [show (∫ x, h x ^ 2 + ‖gradient h x‖ ^ 2 ∂diskVolume) = _ from integral_add ih ih',
    integral_const_mul, show (∫ x, 3 * g x ^ 2 + 2 * ‖gradient g x‖ ^ 2 ∂diskVolume) = _
      from integral_add (ig.const_mul 3) (ig'.const_mul 2), integral_const_mul, integral_const_mul] at hi
  have hI : (∫ x, h x ^ 2 ∂diskVolume) + (∫ x, ‖gradient h x‖ ^ 2 ∂diskVolume) ≤
      (5 * M ^ 2) * ∫ x, ‖gradient g x‖ ^ 2 ∂diskVolume := by
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
      (by norm_num : (0 : ℝ) ≤ 3)) (sq_nonneg M)
    have ha := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 3))
        (2 * ∫ x, ‖gradient g x‖ ^ 2 ∂diskVolume)) (sq_nonneg M)
    linarith only [hi, hle, ha]
  rw [homogeneous_ground_identity hw hχ hh hχpos heq]
  calc
    _ ≤ m ^ 2 * ∫ x, ‖gradient g x‖ ^ 2 ∂diskVolume := by
      rw [mul_comm (5 * M ^ 2), ← div_le_iff₀ hM₂] at hI
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hI (sq_nonneg m)
    _ = ∫ x, m ^ 2 * ‖gradient g x‖ ^ 2 ∂diskVolume := (integral_const_mul _ _).symm
    _ ≤ _ := by
      apply integral_mono_ae (ig'.const_mul _) (integrable_disk_of_continuous
        ((hχ.continuous.pow 2).mul ((continuous_diskGradient hg₁).norm.pow 2)))
      filter_upwards [ae_restrict_mem (μ := volume)
        (isOpen_ball (x := (0 : Plane)) (ε := 1)).measurableSet] with x hx
      have hhx : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (hpos x hhx) 2) (sq_nonneg _)

end

end KPZ.DiskProblem
