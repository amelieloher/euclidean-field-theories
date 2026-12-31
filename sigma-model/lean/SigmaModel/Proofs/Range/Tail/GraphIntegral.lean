module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration in a closed graph
Used for RelaxHeatInverse, P2:L6549, L6589–6593.
-/

public section

open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel.RangeTail

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Integrating a pair in a closed submodule preserves membership. -/
theorem integral_graph {T : Type*} [MeasurableSpace T] {ρ : Measure T}
    {K : Submodule ℂ (WithLp 2 (E × F))} (hK : IsClosed (K : Set (WithLp 2 (E × F))))
    {a : T → E} {b : T → F} (ha : Integrable a ρ) (hb : Integrable b ρ)
    (h : ∀ᵐ t ∂ρ, WithLp.toLp 2 (a t, b t) ∈ K) :
    WithLp.toLp 2 (∫ t, a t ∂ρ, ∫ t, b t ∂ρ) ∈ K := by
  let w := fun t => WithLp.toLp 2 (a t, b t)
  have hi : Integrable w ρ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.integrable_comp
      (ha.prodMk hb)
  let : CompleteSpace K := hK.completeSpace_coe
  let P := K.starProjection
  have he : P (∫ t, w t ∂ρ) = ∫ t, w t ∂ρ := by
    rw [← P.integral_comp_comm hi]
    exact integral_congr_ae (h.mono fun t ht => Submodule.starProjection_eq_self_iff.mpr ht)
  have hm : (∫ t, w t ∂ρ) ∈ K := Submodule.starProjection_eq_self_iff.mp he
  have hpair : (∫ t, w t ∂ρ) = WithLp.toLp 2 (∫ t, a t ∂ρ, ∫ t, b t ∂ρ) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ E F).injective
    apply Prod.ext
    · exact ((WithLp.fstL 2 ℂ E F).integral_comp_comm hi).symm
    · exact ((WithLp.sndL 2 ℂ E F).integral_comp_comm hi).symm
  exact hpair ▸ hm

end SigmaModel.RangeTail
