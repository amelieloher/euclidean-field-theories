module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-! Projection onto a closed span, as used at L7580–L7587. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.PointWeakAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A self-adjoint map fixing a dense subset of a closed subspace controls the projection. -/
theorem projection_le_of_fixed (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (a : E) (K : E → E) (hK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    (hfix : ∀ y ∈ S, K y = y) :
    ‖S.starProjection a‖ ≤ ‖K a‖ := by
  have he : S.starProjection a = S.starProjection (K a) := by
    have hp : S.starProjection a - S.starProjection (K a) ∈ S :=
      S.sub_mem (S.starProjection_apply_mem _) (S.starProjection_apply_mem _)
    let d := S.starProjection a - S.starProjection (K a)
    have hz : ⟪d, d⟫_ℝ = 0 := by
      dsimp only [d] at *
      rw [inner_sub_left, S.inner_starProjection_left_eq_right,
        S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hp,
        hK, hfix _ hp, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  rw [he]
  exact S.norm_starProjection_apply_le _

/-- Recover the squared projection norm from a dense sequence in the subspace. -/
theorem projection_norm_sq_eq_iSup (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (a : E) (v : ℕ → E) (hv : ∀ k, v k ∈ S)
    (hd : (S : Set E) ⊆ closure (Set.range v)) :
    ENNReal.ofReal (‖S.starProjection a‖ ^ 2) =
      ⨆ k, ENNReal.ofReal (2 * ⟪a, v k⟫_ℝ - ‖v k‖ ^ 2) := by
  let b := S.starProjection a
  have hi (y : E) (hy : y ∈ S) : ⟪a, y⟫_ℝ = ⟪b, y⟫_ℝ := by
    rw [show ⟪b, y⟫_ℝ = _ from S.inner_starProjection_left_eq_right _ _,
      S.starProjection_eq_self_iff.mpr hy]
  have hb : ∀ y ∈ S, 2 * ⟪a, y⟫_ℝ - ‖y‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    intro y hy
    rw [hi y hy]
    have h := norm_sub_sq (𝕜 := ℝ) b y
    change ‖b - y‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, y⟫_ℝ + ‖y‖ ^ 2 at h
    nlinarith [sq_nonneg ‖b - y‖]
  apply le_antisymm
  · have hp : b ∈ closure (Set.range v) := hd (S.starProjection_apply_mem _)
    have hc : IsClosed {y : E | ENNReal.ofReal (2 * ⟪a, y⟫_ℝ - ‖y‖ ^ 2) ≤
        ⨆ k, ENNReal.ofReal (2 * ⟪a, v k⟫_ℝ - ‖v k‖ ^ 2)} := by
      apply isClosed_le _ continuous_const
      exact ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (continuous_const.inner continuous_id)).sub
          (continuous_norm.pow 2))
    have hh := closure_minimal (s := Set.range v) (t := _) (fun y ⟨k, hk⟩ => by
      rw [← hk]
      exact le_iSup (fun k => ENNReal.ofReal (2 * ⟪a, v k⟫_ℝ - ‖v k‖ ^ 2)) k) hc hp
    change ENNReal.ofReal (2 * ⟪a, b⟫_ℝ - ‖b‖ ^ 2) ≤ _ at hh
    rw [hi b (S.starProjection_apply_mem _), real_inner_self_eq_norm_sq] at hh
    convert hh using 2
    ring
  · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (hb _ (hv k))

end SigmaModel.PointWeakAux
