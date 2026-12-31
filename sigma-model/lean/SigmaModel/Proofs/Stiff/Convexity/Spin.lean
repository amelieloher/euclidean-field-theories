module

public import SigmaModel.Defs.Stiff.Potential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Frames and the truncated spin map

P2:L2465–2467, L2536: the cutoff coordinate is smooth and compactly supported, and the
spin map of one site has first and second derivatives bounded uniformly in the frame.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Filter Set SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

variable {d : ℕ}

/-- Every unit vector has a tangent isometric frame. -/
theorem exists_isometry_perp (T : Amb (d+1)) (hT : ‖T‖ = 1) :
    ∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1), ∀ a, inner ℝ T (e a) = 0 := by
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, norm_zero] at hT
    exact zero_ne_one hT
  have h1 : Module.finrank ℝ (ℝ ∙ T)ᗮ = d := by
    have := (ℝ ∙ T).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hT0, finrank_euclideanSpace_fin] at this
    omega
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ T)ᗮ).reindex (finCongr h1)
  refine ⟨(ℝ ∙ T)ᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun a => ?_⟩
  exact (b.repr.symm a).property T (Submodule.mem_span_singleton_self T)

variable (χ : PassProfile (1/32) (1/16)) {τ : ℝ}

theorem cut_eq_self (hτ : 0 < τ) {z : Amb d} (hz : ‖z‖ ≤ τ/32) : cutCoord χ τ z = z := by
  rw [cutCoord, χ.one _ (by rw [div_le_iff₀ hτ]; linarith), one_smul]

theorem cut_eq_zero (hτ : 0 < τ) {z : Amb d} (hz : τ/16 ≤ ‖z‖) : cutCoord χ τ z = 0 := by
  rw [cutCoord, χ.zero _ (by rw [ge_iff_le, le_div_iff₀ hτ]; linarith), zero_smul]

theorem norm_cut_le (hτ : 0 < τ) (z : Amb d) : ‖cutCoord χ τ z‖ ≤ τ/16 := by
  rcases le_total ‖z‖ (τ/16) with h | h
  · rw [cutCoord, norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2).trans h
  · rw [cut_eq_zero χ hτ h, norm_zero]
    positivity

theorem cut_contDiff (hτ : 0 < τ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutCoord χ τ : Amb d → Amb d) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    have : ∀ᶠ w in 𝓝 (0 : Amb d), ‖w‖ < τ/32 := by
      refine continuous_norm.continuousAt.eventually_lt_const ?_
      change ‖(0 : Amb d)‖ < τ/32
      rw [norm_zero]
      positivity
    filter_upwards [this] with w hw
    exact cut_eq_self χ hτ hw.le
  · exact (χ.smooth.contDiffAt.comp z ((contDiffAt_norm ℝ hz).div_const τ)).smul contDiffAt_id

theorem cut_compact (hτ : 0 < τ) : HasCompactSupport (cutCoord χ τ : Amb d → Amb d) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (τ/16)) fun z hz => ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact cut_eq_zero χ hτ hz.le

/-- The normal component of the truncated spin. -/
@[expose] noncomputable def height (τ : ℝ) (z : Amb d) : ℝ :=
  Real.sqrt (1 - ‖cutCoord χ τ z‖ ^ 2)

theorem one_sub_cut_pos (hτ : 0 < τ) (hτ1 : τ < 1) (z : Amb d) :
    0 < 1 - ‖cutCoord χ τ z‖ ^ 2 := by
  have h := norm_cut_le χ hτ z
  nlinarith [norm_nonneg (cutCoord χ τ z)]

theorem height_contDiff (hτ : 0 < τ) (hτ1 : τ < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (height χ τ : Amb d → ℝ) :=
  (contDiff_const.sub ((cut_contDiff χ hτ).norm_sq ℝ)).sqrt
    fun z => (one_sub_cut_pos χ hτ hτ1 z).ne'

/-- The spin map of one site. -/
@[expose] noncomputable def siteSpin (τ : ℝ) (T : Amb (d+1)) (E : Amb d →L[ℝ] Amb (d+1))
    (z : Amb d) : Amb (d+1) :=
  height χ τ z • T + E (cutCoord χ τ z)

theorem siteSpin_contDiff (hτ : 0 < τ) (hτ1 : τ < 1) (T : Amb (d+1))
    (E : Amb d →L[ℝ] Amb (d+1)) : ContDiff ℝ (⊤ : ℕ∞) (siteSpin χ τ T E) :=
  ((height_contDiff χ hτ hτ1).smul contDiff_const).add (E.contDiff.comp (cut_contDiff χ hτ))

private theorem jets_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Amb d → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ m f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- First and second derivatives of the spin map, uniformly in the frame. -/
theorem siteSpin_bounds (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (T : Amb (d+1)) (E : Amb d →L[ℝ] Amb (d+1)),
      ‖T‖ ≤ 1 → (∀ w, ‖E w‖ ≤ ‖w‖) → ∀ z v w : Amb d,
        ‖fderiv ℝ (siteSpin χ τ T E) z v‖ ≤ K₁ * ‖v‖ ∧
        ‖fderiv ℝ (fderiv ℝ (siteSpin χ τ T E)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖ := by
  let s : Amb d → ℝ := fun z => height χ τ z - 1
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := (height_contDiff χ hτ hτ1).sub contDiff_const
  have hsc : HasCompactSupport s := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (τ/16)) fun z hz => ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    simp [s, height, cut_eq_zero χ hτ hz.le]
  have hc := cut_contDiff (d := d) χ hτ
  have hcc := cut_compact (d := d) χ hτ
  obtain ⟨A1, hA1, hs1⟩ := jets_compact hs hsc 1
  obtain ⟨A2, hA2, hs2⟩ := jets_compact hs hsc 2
  obtain ⟨B1, hB1, hc1⟩ := jets_compact hc hcc 1
  obtain ⟨B2, hB2, hc2⟩ := jets_compact hc hcc 2
  refine ⟨A1+B1, A2+B2, add_nonneg hA1 hB1, add_nonneg hA2 hB2, ?_⟩
  intro T E hT hE z v w
  have h2s : ContDiff ℝ 2 s := hs.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h2c : ContDiff ℝ 2 (cutCoord χ τ : Amb d → Amb d) :=
    hc.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have he : siteSpin χ τ T E = fun y => s y • T + T + E (cutCoord χ τ y) := by
    funext y
    simp only [siteSpin, s, sub_smul, one_smul, sub_add_cancel]
  have hd1 : fderiv ℝ (siteSpin χ τ T E) =
      fun y => (fderiv ℝ s y).smulRight T + E.comp (fderiv ℝ (cutCoord χ τ) y) := by
    funext y
    rw [he]
    refine HasFDerivAt.fderiv ?_
    exact (((h2s.differentiable (by simp) y).hasFDerivAt.smul_const T).add_const T).add
      (E.hasFDerivAt.comp y (h2c.differentiable (by simp) y).hasFDerivAt)
  have hds : DifferentiableAt ℝ (fderiv ℝ s) z :=
    (h2s.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  have hdc : DifferentiableAt ℝ (fderiv ℝ (cutCoord χ τ : Amb d → Amb d)) z :=
    (h2c.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  have hd2 : fderiv ℝ (fderiv ℝ (siteSpin χ τ T E)) z v w =
      (fderiv ℝ (fderiv ℝ s) z v w) • T +
        E (fderiv ℝ (fderiv ℝ (cutCoord χ τ)) z v w) := by
    have h1 := ((ContinuousLinearMap.smulRightL ℝ (Amb d) (Amb (d+1))).flip T).hasFDerivAt.comp
      z hds.hasFDerivAt
    have h2 := (ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb (d+1)) E).hasFDerivAt.comp
      z hdc.hasFDerivAt
    have h3 := h1.add h2
    rw [hd1]
    change fderiv ℝ
      ((⇑((ContinuousLinearMap.smulRightL ℝ (Amb d) (Amb (d+1))).flip T) ∘ fderiv ℝ s) +
        (⇑(ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb (d+1)) E) ∘
          fderiv ℝ (cutCoord χ τ))) z v w = _
    rw [h3.fderiv]
    rfl
  constructor
  · rw [hd1]
    change ‖(fderiv ℝ s z v) • T + E (fderiv ℝ (cutCoord χ τ) z v)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, norm_smul]
    have a1 : ‖fderiv ℝ s z v‖ ≤ A1 * ‖v‖ := by
      have h := (iteratedFDeriv ℝ 1 s z).le_of_opNorm_le (hs1 z) ![v]
      simpa [iteratedFDeriv_one_apply] using h
    have b1 : ‖fderiv ℝ (cutCoord χ τ) z v‖ ≤ B1 * ‖v‖ := by
      have h := (iteratedFDeriv ℝ 1 (cutCoord χ τ : Amb d → Amb d) z).le_of_opNorm_le (hc1 z) ![v]
      simpa [iteratedFDeriv_one_apply] using h
    refine add_le_add ?_ ((hE _).trans b1)
    exact (mul_le_of_le_one_right (norm_nonneg _) hT).trans a1
  · rw [hd2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have a2 : ‖fderiv ℝ (fderiv ℝ s) z v w‖ ≤ A2 * ‖v‖ * ‖w‖ := by
      have h := (iteratedFDeriv ℝ 2 s z).le_of_opNorm_le (hs2 z) ![v, w]
      simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using h
    have b2 : ‖fderiv ℝ (fderiv ℝ (cutCoord χ τ)) z v w‖ ≤ B2 * ‖v‖ * ‖w‖ := by
      have h := (iteratedFDeriv ℝ 2 (cutCoord χ τ : Amb d → Amb d) z).le_of_opNorm_le
        (hc2 z) ![v, w]
      simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using h
    rw [add_mul, add_mul]
    refine add_le_add ?_ ((hE _).trans b2)
    exact (mul_le_of_le_one_right (norm_nonneg _) hT).trans a2

end SigmaModel.ConditionalConvexity
