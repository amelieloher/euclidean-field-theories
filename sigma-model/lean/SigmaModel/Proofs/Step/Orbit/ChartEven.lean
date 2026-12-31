module

public import SigmaModel.Proofs.Step.Orbit.FixedChart
public import SigmaModel.Proofs.Step.Orbit.SquareHessian
public import SigmaModel.Defs.Step.Over

/-! Tangent inversion in the old term's fixed-pole chart (L1859). -/

public section

namespace SigmaModel.Orbit

/-- Reflection in the pole's line implements inversion of the graph-chart coordinates. -/
theorem chart_tangent_reflection {n : ℕ} (e : Sph n) (z : Amb n) :
    (ℝ ∙ (e : Amb n)).reflection (chartSpin e z : Amb n) =
      (chartSpin e (-z) : Amb n) := by
  let R := (ℝ ∙ (e : Amb n)).reflection
  let v := tang (e : Amb n) z
  have he : R e = (e : Amb n) :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have htan : inner ℝ (e : Amb n) v = 0 := by
    simp [v, tang, inner_sub_right, inner_smul_right]
  have hv : v ∈ (ℝ ∙ (e : Amb n))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr htan
  have hRv : R v = -v := by
    have h := Submodule.reflection_orthogonal_apply (ℝ ∙ (e : Amb n)) v
    rw [Submodule.reflection_mem_subspace_eq_self hv] at h
    simpa [R] using (congrArg Neg.neg h).symm
  have hneg : tang (e : Amb n) (-z) = -v := by
    change tangL (e : Amb n) (-z) = -tangL (e : Amb n) z
    rw [map_neg]
  change R (chartSpin e z : Amb n) = (chartSpin e (-z) : Amb n)
  unfold chartSpin
  simp only [hneg, norm_neg]
  split_ifs with h
  · change R (√(1 - ‖v‖ ^ 2) • (e : Amb n) + v) =
      √(1 - ‖v‖ ^ 2) • (e : Amb n) + -v
    rw [map_add, map_smul, he, hRv]
  · change R (-(e : Amb n)) = -(e : Amb n)
    rw [map_neg, he]

end SigmaModel.Orbit
