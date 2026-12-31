module

public import YMFlow.M2.Proofs.GaussEquation.HS1
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# x.gaussequation, helper: cut-offs `h_n = h χ(A/(n+1))`

`χ` is a smooth bump, `1` on the unit ball and supported in the ball of radius `2`. `h_n` is `C¹` with compact
support, so it is a test function (bounded with its derivative); `|h_n| ≤ |h|`,
`‖Dh_n‖ ≤ ‖Dh‖ + K|h|` with `K = sup ‖Dχ‖`, and `h_n = h` near any `A` for `n` large.
-/

@[expose] public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set Filter Topology

namespace YMFlow.M2.Proofs.GaussEquation

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The bump `χ`: `1` on the unit ball, supported in the ball of radius `2`. -/
def bumpW (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ContDiffBump (0 : W) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- The cut-off `h_n = h χ(A/(n+1))`. -/
def cutF (h : W → ℝ) (n : ℕ) : W → ℝ := fun A => h A * bumpW W (((n : ℝ) + 1)⁻¹ • A)

theorem bumpW_facts : ContDiff ℝ 1 (bumpW W) ∧ ∃ K, ∀ y, ‖fderiv ℝ (bumpW W) y‖ ≤ K := by
  have hc : ContDiff ℝ 1 (bumpW W) := (bumpW W).contDiff
  exact ⟨hc, (hc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) (bumpW W).hasCompactSupport)⟩

theorem cut_hasFDerivAt {h : W → ℝ} (hh : ContDiff ℝ 1 h) (n : ℕ) (A : W) :
    HasFDerivAt (cutF h n) (h A • ((fderiv ℝ (bumpW W) ((((n : ℝ) + 1)⁻¹) • A)).comp
      ((((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ W)) +
        bumpW W ((((n : ℝ) + 1)⁻¹) • A) • fderiv ℝ h A) A := by
  have h1 := ((hh.differentiable one_ne_zero) A).hasFDerivAt
  have h2 : HasFDerivAt (fun A : W => bumpW W ((((n : ℝ) + 1)⁻¹) • A))
      ((fderiv ℝ (bumpW W) ((((n : ℝ) + 1)⁻¹) • A)).comp
        ((((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ W)) A :=
    ((bumpW_facts.1.differentiable one_ne_zero) _).hasFDerivAt.comp A
      ((hasFDerivAt_id A).const_smul (((n : ℝ) + 1)⁻¹))
  exact h1.mul h2

theorem cut_contDiff {h : W → ℝ} (hh : ContDiff ℝ 1 h) (n : ℕ) : ContDiff ℝ 1 (cutF h n) :=
  hh.mul (bumpW_facts.1.comp (contDiff_id.const_smul _))

theorem cut_bounded {h : W → ℝ} (hh : ContDiff ℝ 1 h) (n : ℕ) :
    ∃ C : ℝ, ∀ A, |cutF h n A| ≤ C ∧ ‖fderiv ℝ (cutF h n) A‖ ≤ C := by
  have hne : (((n : ℝ) + 1)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
  have hcs : HasCompactSupport (cutF h n) :=
    HasCompactSupport.mul_left (f := h) ((bumpW W).hasCompactSupport.comp_smul hne)
  obtain ⟨C1, hC1⟩ := (cut_contDiff hh n).continuous.bounded_above_of_compact_support hcs
  obtain ⟨C2, hC2⟩ := ((cut_contDiff hh n).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  exact ⟨max C1 C2, fun A => ⟨by rw [← Real.norm_eq_abs]; exact (hC1 A).trans (le_max_left _ _),
    (hC2 A).trans (le_max_right _ _)⟩⟩

theorem cut_le (h : W → ℝ) (n : ℕ) (A : W) : |cutF h n A| ≤ |h A| := by
  unfold cutF
  rw [abs_mul]
  have h0 := (bumpW W).nonneg (x := (((n : ℝ) + 1)⁻¹) • A)
  have h1 := (bumpW W).le_one (x := (((n : ℝ) + 1)⁻¹) • A)
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem cut_fderiv_le {h : W → ℝ} (hh : ContDiff ℝ 1 h) {K : ℝ}
    (hK : ∀ y, ‖fderiv ℝ (bumpW W) y‖ ≤ K) (n : ℕ) (A : W) :
    ‖fderiv ℝ (cutF h n) A‖ ≤ ‖fderiv ℝ h A‖ + K * |h A| := by
  rw [(cut_hasFDerivAt hh n A).fderiv]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hc0 : 0 ≤ (((n : ℝ) + 1)⁻¹) := by positivity
  have hc1 : (((n : ℝ) + 1)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  have e1 : ‖fderiv ℝ (bumpW W) ((((n : ℝ) + 1)⁻¹) • A) ((((n : ℝ) + 1)⁻¹) • v)‖ ≤ K * ‖v‖ := by
    refine ((fderiv ℝ (bumpW W) _).le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hc0]
    calc _ ≤ K * ((((n : ℝ) + 1)⁻¹) * ‖v‖) := mul_le_mul_of_nonneg_right (hK _) (by positivity)
      _ ≤ K * (1 * ‖v‖) := by gcongr
      _ = K * ‖v‖ := by ring
  have e2 : ‖fderiv ℝ h A v‖ ≤ ‖fderiv ℝ h A‖ * ‖v‖ := (fderiv ℝ h A).le_opNorm v
  have h0 := (bumpW W).nonneg (x := (((n : ℝ) + 1)⁻¹) • A)
  have h1 := (bumpW W).le_one (x := (((n : ℝ) + 1)⁻¹) • A)
  rw [Real.norm_eq_abs] at e1 e2 ⊢
  calc |h A * fderiv ℝ (bumpW W) ((((n : ℝ) + 1)⁻¹) • A) ((((n : ℝ) + 1)⁻¹) • v) +
        bumpW W ((((n : ℝ) + 1)⁻¹) • A) * fderiv ℝ h A v|
      ≤ |h A| * (K * ‖v‖) + 1 * (‖fderiv ℝ h A‖ * ‖v‖) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul h1 e2 (abs_nonneg _) zero_le_one
    _ = (‖fderiv ℝ h A‖ + K * |h A|) * ‖v‖ := by ring

theorem cut_eventually (h : W → ℝ) (A : W) : ∀ᶠ n in atTop, cutF h n =ᶠ[𝓝 A] h := by
  refine eventually_atTop.2 ⟨⌈‖A‖⌉₊ + 1, fun n hn => ?_⟩
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds A one_pos) fun A' hA' => ?_
  have hd : ‖A'‖ ≤ ‖A‖ + 1 := by
    have := norm_le_norm_add_norm_sub' A' A
    rw [Metric.mem_ball, dist_eq_norm] at hA'
    linarith
  have hn' : ‖A‖ + 1 ≤ (n : ℝ) + 1 := by
    have h1 : ‖A‖ ≤ ⌈‖A‖⌉₊ := Nat.le_ceil _
    have h2 : ((⌈‖A‖⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hball : (((n : ℝ) + 1)⁻¹) • A' ∈ Metric.closedBall (0 : W) (bumpW W).rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    show ((n : ℝ) + 1)⁻¹ * ‖A'‖ ≤ 1
    rw [inv_mul_le_iff₀ hpos, mul_one]
    linarith
  show h A' * bumpW W _ = h A'
  rw [(bumpW W).one_of_mem_closedBall hball, mul_one]

end YMFlow.M2.Proofs.GaussEquation
