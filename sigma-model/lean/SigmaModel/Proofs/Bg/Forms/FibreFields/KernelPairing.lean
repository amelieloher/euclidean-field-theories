module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Core
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Measurable fibre norms and pairings for L4753, L5410–L5414. -/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped InnerProductSpace

namespace SigmaModel.Bg.FibreFields

open FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}
variable {X : Type} [MeasurableSpace X] (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]

theorem measurable_section_eLpNorm (W : X × Config ι n → Idx ι n p → 𝕜)
    (hW : Measurable W) :
    Measurable fun η => eLpNorm (fun q => arr (W (η, q))) 2 (κ η) := by
  have hA : Measurable fun z => arr (W z) := continuous_arr.measurable.comp hW
  have he : (fun η => eLpNorm (fun q => arr (W (η, q))) 2 (κ η)) =
      fun η => (∫⁻ q, ‖arr (W (η, q))‖ₑ ^ ((2 : ENNReal).toReal) ∂κ η) ^
        (1 / (2 : ENNReal).toReal) := by
    funext η
    exact eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (hA.comp (measurable_prodMk_left (x := η))).aestronglyMeasurable
  rw [he]
  exact (hA.enorm.pow_const _ |>.lintegral_kernel_prod_right').pow_const _

theorem measurableSet_section_memLp (W : X × Config ι n → Idx ι n p → 𝕜)
    (hW : Measurable W) :
    MeasurableSet {η | MemLp (fun q => arr (W (η, q))) 2 (κ η)} := by
  have he : {η | MemLp (fun q => arr (W (η, q))) 2 (κ η)} =
      {η | eLpNorm (fun q => arr (W (η, q))) 2 (κ η) < ⊤} := by
    rfl
  rw [he]
  exact measurableSet_lt (measurable_section_eLpNorm κ W hW) measurable_const

/-- A measurable representative on each fibre gives a measurable fibre norm. -/
theorem measurable_norm_of_class (V : ∀ η, FormSp 𝕜 (κ η) p)
    (W : X × Config ι n → Idx ι n p → 𝕜) (hW : Measurable W)
    (hV : ∀ η, IsClass (V η) (fun q => W (η, q))) : Measurable fun η => ‖V η‖ := by
  have he : (fun η => ‖V η‖) =
      fun η => (eLpNorm (fun q => arr (W (η, q))) 2 (κ η)).toReal := by
    funext η
    change ‖(V η).val‖ = _
    rw [Lp.norm_def, eLpNorm_congr_ae (hV η)]
  rw [he]
  exact (measurable_section_eLpNorm κ W hW).ennreal_toReal

/-- Pairing a projected class with a form is a raw integral on square integrable fibres. -/
theorem inner_cls_of_class {ν : Measure (Config ι n)}
    (W W' : Config ι n → Idx ι n p → 𝕜)
    (V : FormSp 𝕜 ν p) (hV : IsClass V W') :
    ⟪cls ν W, V⟫_𝕜 =
      if MemLp (fun q => arr (W q)) 2 ν then
        ∫ q, ⟪arr (W q), arr (W' q)⟫_𝕜 ∂ν else 0 := by
  classical
  by_cases h : MemLp (fun q => arr (W q)) 2 ν
  · rw [ite_eq_left h, cls, dite_eq_left h,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp, hV] with q hq hq'
    rw [hq, show V.val q = arr (W' q) from hq']
  · rw [ite_eq_right h, cls, dite_eq_right h, inner_zero_left]

theorem measurable_inner_cls_of_class
    (W W' : X × Config ι n → Idx ι n p → 𝕜)
    (hW : Measurable W) (hW' : Measurable W')
    (V : ∀ η, FormSp 𝕜 (κ η) p) (hV : ∀ η, IsClass (V η) (fun q => W' (η, q))) :
    Measurable fun η => ⟪cls (κ η) (fun q => W (η, q)), V η⟫_𝕜 := by
  classical
  simp_rw [inner_cls_of_class _ _ _ (hV _)]
  have hi : Measurable fun z => ⟪arr (W z), arr (W' z)⟫_𝕜 :=
    (continuous_inner (𝕜 := 𝕜)).measurable.comp
      ((continuous_arr.measurable.comp hW).prodMk (continuous_arr.measurable.comp hW'))
  exact Measurable.ite (measurableSet_section_memLp κ W hW)
    (hi.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable measurable_const

end SigmaModel.Bg.FibreFields
