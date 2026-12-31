module

public import SigmaModel.Proofs.FormCalc.Subdivision.Dual

/-! Integral expressions for smooth dual tests and bounds on projected costs (L4730–L4756). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Subdivision

open Bg.FibreFields

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

theorem class_memLp {V : FormSp 𝕜 ν p} {W : Config ι n → Idx ι n p → 𝕜}
    (hV : IsClass V W) : MemLp (fun q => arr (W q)) 2 ν :=
  (memLp_congr_ae hV).1 (Lp.memLp V.val)

theorem integrable_inner_arrays {W Z : Config ι n → Idx ι n p → 𝕜}
    (hW : MemLp (fun q => arr (W q)) 2 ν) (hZ : MemLp (fun q => arr (Z q)) 2 ν) :
    Integrable (fun q => ⟪arr (W q), arr (Z q)⟫_𝕜) ν := by
  apply (L2.integrable_inner (hW.toLp _) (hZ.toLp _)).congr
  filter_upwards [hW.coeFn_toLp, hZ.coeFn_toLp] with q hq hz
  rw [hq, hz]

/-- Density of the smooth dual functional against an arbitrary square integrable array. -/
@[expose] noncomputable def testDensity (w : ι → ℝ) (W : Config ι n → Idx ι n p → 𝕜)
    (a : Smooth 𝕜 ι n p) (q : Config ι n) : ℝ :=
  2 * RCLike.re ⟪arr (W q), arr (a.val q)⟫_𝕜 -
    ‖arr (a.val q)‖ ^ 2 - ‖arr (a.ext w q)‖ ^ 2

theorem testDensity_integrable [IsFiniteMeasure ν] (w : ι → ℝ)
    {W : Config ι n → Idx ι n p → 𝕜} (hW : MemLp (fun q => arr (W q)) 2 ν)
    (a : Smooth 𝕜 ι n p) : Integrable (testDensity w W a) ν := by
  obtain ⟨ha, hd, _⟩ := (Bg.SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
  have hi := integrable_inner_arrays hW (class_memLp ha)
  have hr : Integrable (fun q => RCLike.re ⟪arr (W q), arr (a.val q)⟫_𝕜) ν :=
    (RCLike.reCLM (K := 𝕜)).integrable_comp hi
  exact ((hr.const_mul 2).sub ((memLp_two_iff_integrable_sq_norm
    (class_memLp ha).aestronglyMeasurable).mp (class_memLp ha))).sub
    ((memLp_two_iff_integrable_sq_norm (class_memLp hd).aestronglyMeasurable).mp (class_memLp hd))

theorem testValue_eq_integral [IsFiniteMeasure ν] (w : ι → ℝ)
    {W : Config ι n → Idx ι n p → 𝕜} (hW : MemLp (fun q => arr (W q)) 2 ν)
    (a : Smooth 𝕜 ι n p) :
    testValue (cls ν W) w a = ∫ q, testDensity w W a q ∂ν := by
  obtain ⟨ha, hd, _⟩ := (Bg.SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
  have hi := integrable_inner_arrays hW (class_memLp ha)
  have hr : Integrable (fun q => RCLike.re ⟪arr (W q), arr (a.val q)⟫_𝕜) ν :=
    (RCLike.reCLM (K := 𝕜)).integrable_comp hi
  have hna := (memLp_two_iff_integrable_sq_norm
    (class_memLp ha).aestronglyMeasurable).mp (class_memLp ha)
  have hnd := (memLp_two_iff_integrable_sq_norm
    (class_memLp hd).aestronglyMeasurable).mp (class_memLp hd)
  rw [testValue, inner_cls_of_class W a.val _ ha, ite_eq_left hW,
    class_norm_sq ha, class_norm_sq hd]
  unfold testDensity
  rw [integral_sub (f := fun q => 2 * RCLike.re ⟪arr (W q), arr (a.val q)⟫_𝕜 -
      ‖arr (a.val q)‖ ^ 2) ((hr.const_mul 2).sub hna) hnd,
    integral_sub (f := fun q => 2 * RCLike.re ⟪arr (W q), arr (a.val q)⟫_𝕜)
      (hr.const_mul 2) hna, integral_const_mul]
  have h := (RCLike.reCLM (K := 𝕜)).integral_comp_comm hi
  change (∫ q, RCLike.re ⟪arr (W q), arr (a.val q)⟫_𝕜 ∂ν) = _ at h
  rw [h, RCLike.reCLM_apply]

theorem minCost_le_integral (w : ι → ℝ) {W : Config ι n → Idx ι n p → 𝕜}
    (hW : MemLp (fun q => arr (W q)) 2 ν) :
    minCost w (cls ν W) ≤ ∫ q, ‖arr (W q)‖ ^ 2 ∂ν := by
  have h₁ := (extGraph 𝕜 ν w p).norm_starProjection_apply_le
    (WithLp.toLp 2 (cls ν W, 0))
  have h₂ := (formSpace 𝕜 ν p).norm_orthogonalProjectionOnto_apply_le (hW.toLp _)
  have h₃ : ‖cls ν W‖ ≤ ‖hW.toLp _‖ := by
    rwa [cls, dite_eq_left hW]
  have h₄ : ‖minPair (extGraph 𝕜 ν w p) (cls ν W)‖ ≤ ‖cls ν W‖ := by
    simpa [minPair, WithLp.prod_norm_eq_of_L2] using h₁
  have hn : ‖hW.toLp _‖ ^ 2 = ∫ q, ‖arr (W q)‖ ^ 2 ∂ν := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [← integral_ofReal]
    have he := L2.inner_def (𝕜 := 𝕜) (hW.toLp _) (hW.toLp _)
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at he
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [hW.coeFn_toLp] with q hq
    rw [hq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  rw [← hn, minCost]
  gcongr
  exact h₄.trans h₃

end SigmaModel.FormCalc.Subdivision
