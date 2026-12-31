module

public import SigmaModel.Statements.Point.Limit

/-! PointTwoTime, L225–L226 and L458–L463. Adapted from the project survey's TwoTime.lean. -/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel

theorem PointTwoTime.proof : PointTwoTime.Stmt := by
  intro n R hR hn hR₃ β hβ Ω hΩ P hP q hq F G t
  let μ := torusLaw β R R n
  have h0 : heat μ 0 = 1 := by simp [heat, graphHeat]
  let Gstar : C(Config (Site R R) n, ℂ) :=
    ⟨fun q => star (G q), continuous_star.comp G.continuous⟩
  have h := hq.law [(t, Gstar), (0, F)]
  simp only [pathProd, iterHeat, zero_add, mul_one, NNReal.coe_zero] at h
  rw [show heat (torusLaw β R R n) 0 = 1 from h0] at h
  change (∫ o, Gstar (q 0 o) * F (q t o) ∂P) = _
  rw [h]
  have hF : (ContinuousMap.toLp (E := ℂ) ⊤ μ ℂ F) •
      ((1 : FunL2 μ →L[ℂ] FunL2 μ) (ContinuousMap.toLp (E := ℂ) 2 μ ℂ 1)) =
      ContinuousMap.toLp (E := ℂ) 2 μ ℂ F := by
    apply Lp.ext
    refine (Lp.coeFn_lpSMul _ _).trans ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ F,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (1 : C(Config (Site R R) n, ℂ)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F] with x h1 h2 h3
    rw [h3, Pi.smul_apply', one_apply_eq_self, h1, h2]
    simp
  rw [hF, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (ContinuousMap.toLp (E := ℂ) ⊤ μ ℂ Gstar)
      (heat μ t (ContinuousMap.toLp (E := ℂ) 2 μ ℂ F)),
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ Gstar,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ G] with x h1 h2 h3
  rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul]
  simp only [RCLike.inner_apply', starRingEnd_apply, Gstar]
  rfl

end SigmaModel

