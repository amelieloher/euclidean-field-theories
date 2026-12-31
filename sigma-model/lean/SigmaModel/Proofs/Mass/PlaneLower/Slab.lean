module

public import SigmaModel.Statements.Mass.Plane
public import SigmaModel.Proofs.Mass.PlaneLower.Rayleigh
import SigmaModel.Proofs.Reflection.Limits.Symmetry

/-!
# MassPlaneLocalSlab (L6618–L6623)

Centre the two local tests, apply the sector Rayleigh bound to the translated
test, and bound the reflected norms by the ordinary variances.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel
namespace MassPlaneLocalSlabProof

open ReflectionRayleigh

local notation "Ω" => Config (Site 0 0)

variable {n : ℕ} {hn : 0 < n} {β : ℝ}
  {μ : ProbabilityMeasure (Ω n)}

private theorem reflect_preserving (hμ : IsDyadicPlaneLimit hn β μ) :
    MeasurePreserving (reflect (n := n)) μ.1 μ.1 := by
  change MeasurePreserving (fun q x => q (-x.1, x.2)) μ.1 μ.1
  simpa [sqMap] using
    DyadicPlaneSpatialSymmetry.proof n hn β μ hμ 0 (false, true, false)

private theorem halfLocal_center {F : Ω n → ℝ} (hF : IsHalfLocal F) (c : ℝ) :
    IsHalfLocal (fun q => F q - c) := by
  obtain ⟨hm, ⟨C, hC⟩, A, hA, hdep⟩ := hF
  refine ⟨hm.sub measurable_const, ⟨C + |c|, fun q => ?_⟩, A, hA, ?_⟩
  · exact (abs_sub_le (F q) 0 c).trans (by simpa using add_le_add_right (hC q) |c|)
  · intro q r h
    change F q - c = F r - c
    rw [hdep h]

private theorem center_mean_zero {F : Ω n → ℝ} (hF : IsHalfLocal F) :
    (∫ q, (F q - ∫ r, F r ∂μ.1) ∂μ.1) = 0 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  have hFi : Integrable F μ.1 := (halfLocal_memLp hF (p := 1)).integrable
    (by norm_num)
  rw [integral_sub hFi (integrable_const _)]
  simp

private theorem center_reflected_variance (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    {F : Ω n → ℝ} (hF : IsHalfLocal F) :
    reflForm μ.1 (fun q => F q - ∫ r, F r ∂μ.1) (fun q => F q - ∫ r, F r ∂μ.1) ≤
      variance F μ.1 := by
  let C (q : Ω n) := F q - ∫ r, F r ∂μ.1
  have hC : IsHalfLocal C := halfLocal_center hF _
  have hL2 := (PlaneReflectionTransfer.proof n hn β hβ μ hμ C C hC hC).2.2.2
  rw [← pow_two, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hL2
  rw [variance_eq_integral hF.1.aemeasurable]
  exact (le_abs_self _).trans hL2

private theorem covariance_center (hμ : IsDyadicPlaneLimit hn β μ)
    {F G : Ω n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) (t : ℕ) :
    covariance (F ∘ reflect) (G ∘ shiftOne^[t]) μ.1 =
      reflForm μ.1 (fun q => F q - ∫ r, F r ∂μ.1)
        ((fun q => G q - ∫ r, G r ∂μ.1) ∘ shiftOne^[t]) := by
  unfold covariance reflForm
  simp only [Function.comp_apply]
  rw [integral_preserving (reflect_preserving hμ) hF.1,
    integral_preserving ((shift_preserving hμ).iterate t) hG.1]

private theorem invariant_shift {F : Ω n → ℝ} (hF : IsOInvariant F) :
    IsOInvariant (F ∘ shiftOne) := by
  intro g q
  exact hF g (shiftOne q)

end MassPlaneLocalSlabProof

open MassPlaneLocalSlabProof ReflectionRayleigh

theorem MassPlaneLocalSlab.proof : MassPlaneLocalSlab.Stmt := by
  intro n hn β hβ μ hμ sector m hm t F G hF hG hsector
  let Fc (q : Config (Site 0 0) n) := F q - ∫ r, F r ∂μ.1
  let Gc (q : Config (Site 0 0) n) := G q - ∫ r, G r ∂μ.1
  have hFc : IsHalfLocal Fc := halfLocal_center hF _
  have hGc : IsHalfLocal Gc := halfLocal_center hG _
  have hS : sector = true → IsOInvariant Gc := by
    intro hs g q
    change G (rotConfig g q) - _ = G q - _
    rw [(hsector hs).2 g q]
  have hp := MassPlaneRayleigh.mixed_iterate_bound hβ.le hμ
    (Real.exp_nonneg (-m)) hm.1
    (fun H hH hs => invariant_shift (hH hs)) hFc hGc hS (center_mean_zero hG) t
  rw [covariance_center hμ hF hG]
  change |reflForm μ.1 Fc (Gc ∘ shiftOne^[t])| ≤ _
  refine hp.trans ?_
  have hvarF := Real.sqrt_le_sqrt (center_reflected_variance hβ.le hμ hF)
  have hvarG := Real.sqrt_le_sqrt (center_reflected_variance hβ.le hμ hG)
  rw [Real.sqrt_mul (variance_nonneg F μ.1), ← Real.exp_nat_mul, mul_neg]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hvarF hvarG (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

end SigmaModel
