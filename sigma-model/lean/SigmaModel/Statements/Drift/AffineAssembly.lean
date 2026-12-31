module

public import SigmaModel.Defs.Drift.Tensors

/-!
# e.drift.affine, L2304–2308 and L2664–2666

The finite-support Hessian test used to identify the affine coefficient.
-/

@[expose] public section

namespace SigmaModel

/-- (e.drift.affine), L2304–2308, for one term of finite support. -/
theorem drift_affine_test (S : Finset Lattice) (J : Lattice → Lattice → ℝ)
    (hs : ∀ y ∈ S, ∀ z ∈ S, J y z = J z y)
    (h0 : ∀ y ∈ S, ∑ z ∈ S, J y z = 0) (μ : Fin 2) :
    -(1 / 2) * ∑ y ∈ S, ∑ z ∈ S, ((z μ : ℝ) - y μ) ^ 2 * J y z =
      ∑ y ∈ S, ∑ z ∈ S, (y μ : ℝ) * z μ * J y z := by
  have h1 : ∑ y ∈ S, ∑ z ∈ S, (y μ : ℝ) ^ 2 * J y z = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [← Finset.mul_sum, h0 y hy, mul_zero]
  have h2 : ∑ y ∈ S, ∑ z ∈ S, (z μ : ℝ) ^ 2 * J y z = 0 := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => by
      rw [hs z hz y hy]
  have h3 : ∑ y ∈ S, ∑ z ∈ S, ((z μ : ℝ) - y μ) ^ 2 * J y z =
      ∑ y ∈ S, ∑ z ∈ S, (z μ : ℝ) ^ 2 * J y z + ∑ y ∈ S, ∑ z ∈ S, (y μ : ℝ) ^ 2 * J y z -
        2 * ∑ y ∈ S, ∑ z ∈ S, (y μ : ℝ) * z μ * J y z := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  rw [h3, h1, h2]
  ring

end SigmaModel
