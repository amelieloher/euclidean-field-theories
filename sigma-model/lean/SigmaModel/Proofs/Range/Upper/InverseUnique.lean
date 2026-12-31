module

public import SigmaModel.Statements.Main2

/-! Uniqueness of the gradient inverse, P2:L303–305. -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.RelaxUpper

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}

/-- Uniqueness of the new relation, without any property of the graph. -/
theorem inverse_unique {z : ℝ} (hz : 0 ≤ z) {V X Y : FormL2 μ}
    (hX : IsGradientInverse μ z V X) (hY : IsGradientInverse μ z V Y) : X = Y := by
  obtain ⟨hXc, v, W, hv, hW, he⟩ := hX
  obtain ⟨hYc, v', W', hv', hW', he'⟩ := hY
  have hadj : ∀ p ∈ gradGraph μ, ⟪v - v', p.fst⟫_ℂ = ⟪X - Y, p.snd⟫_ℂ := fun p hp => by
    rw [inner_sub_left, inner_sub_left, hv p hp, hv' p hp]
  have hmem : WithLp.toLp 2 (v - v', W - W') ∈ gradGraph μ :=
    (gradGraph μ).sub_mem hW hW'
  have hWz : W - W' = -((z : ℂ) • (X - Y)) := by
    have : W + (z : ℂ) • X = W' + (z : ℂ) • Y := he.trans he'.symm
    rw [smul_sub, neg_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
  have h1 := hadj _ hmem
  change ⟪v - v', v - v'⟫_ℂ = ⟪X - Y, W - W'⟫_ℂ at h1
  rw [hWz, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖v - v'‖ ^ 2 = -(z * ‖X - Y‖ ^ 2) := by
    have := congrArg Complex.re h1
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using this
  have h3 : ‖v - v'‖ = 0 := by
    have : 0 ≤ z * ‖X - Y‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (v - v'), sq_nonneg ‖v - v'‖]
  -- `X - Y` is orthogonal to all gradients and a limit of gradients
  have h4 : ∀ T ∈ closure {Y : FormL2 μ | ∃ u : FunL2 μ, WithLp.toLp 2 (u, Y) ∈ gradGraph μ},
      ⟪X - Y, T⟫_ℂ = 0 := by
    intro T hT
    refine closure_minimal (t := {T | ⟪X - Y, T⟫_ℂ = 0}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hT
    rintro T ⟨u, hu⟩
    have := hadj _ hu
    rw [norm_eq_zero.mp h3] at this
    simpa using this.symm
  have h5 : ⟪X - Y, X - Y⟫_ℂ = 0 := by
    rw [inner_sub_right, h4 X hXc, h4 Y hYc, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h5)

end SigmaModel.RelaxUpper
