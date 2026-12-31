module

public import SigmaModel.Proofs.Drift.FiniteSide.Hessian

/-!
# Site-pair identities for `DriftFiniteSide`

The affine test of L2304–L2308 is the second moment of the site-pair
Hessian once the constant direction has been removed.
-/

public section

namespace SigmaModel.DriftFiniteSide

variable {G : Type*} [Fintype G]

open Classical in
theorem sum_site_directions (a : G → ℝ) :
    (∑ x : G, a x • Pi.single x (1 : ℝ)) = a := by
  funext x
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

open Classical in
theorem hessian_sum_row {f : (G → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hshift : ∀ (a : G → ℝ) (t : ℝ), f (a + t • (fun _ => 1)) = f a) (x : G) :
    ∑ y : G, angleHessian f (Pi.single x 1) (Pi.single y 1) = 0 := by
  rw [← map_sum]
  have hs := sum_site_directions (G := G) (fun _ => 1)
  simp only [one_smul] at hs
  rw [hs]
  exact angleHessian_eq_zero_of_shift hf hshift

open Classical in
theorem hessian_expand {f : (G → ℝ) → ℝ} (a b : G → ℝ) :
    angleHessian f a b = ∑ x : G, ∑ y : G,
      a x * b y * angleHessian f (Pi.single x 1) (Pi.single y 1) := by
  nth_rw 1 [← sum_site_directions a, ← sum_site_directions b]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

open Classical in
theorem hessian_expand_support {f : (G → ℝ) → ℝ} (a b : G → ℝ) (P : Finset G)
    (h : ∀ x y, x ∉ P ∨ y ∉ P → angleHessian f (Pi.single x 1) (Pi.single y 1) = 0) :
    angleHessian f a b = ∑ x ∈ P, ∑ y ∈ P,
      a x * b y * angleHessian f (Pi.single x 1) (Pi.single y 1) := by
  rw [hessian_expand]
  symm
  calc
    _ = ∑ x ∈ P, ∑ y : G, a x * b y * angleHessian f (Pi.single x 1) (Pi.single y 1) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_subset (Finset.subset_univ P) fun y _ hy => by
        rw [h x y (Or.inr hy), mul_zero]
    _ = _ := Finset.sum_subset (Finset.subset_univ P) fun x _ hx =>
      Finset.sum_eq_zero fun y _ => by rw [h x y (Or.inl hx), mul_zero]

omit [Fintype G] in
theorem centered_pair_test (S : Finset G) (J : G → G → ℝ) (a : G → ℝ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, J x y = J y x)
    (hz : ∀ x ∈ S, ∑ y ∈ S, J x y = 0) :
    ∑ x ∈ S, ∑ y ∈ S, (a y - a x) ^ 2 * J x y =
      -2 * ∑ x ∈ S, ∑ y ∈ S, a x * a y * J x y := by
  have h₁ : ∑ x ∈ S, ∑ y ∈ S, a x ^ 2 * J x y = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [← Finset.mul_sum, hz x hx, mul_zero]
  have h₂ : ∑ x ∈ S, ∑ y ∈ S, a y ^ 2 * J x y = 0 := by
    rw [Finset.sum_comm, ← h₁]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hs y hy x hx]
  calc
    _ = (∑ x ∈ S, ∑ y ∈ S, a y ^ 2 * J x y) +
        (∑ x ∈ S, ∑ y ∈ S, a x ^ 2 * J x y) +
        (-2 * ∑ x ∈ S, ∑ y ∈ S, a x * a y * J x y) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by rw [h₁, h₂, add_zero, zero_add]

end SigmaModel.DriftFiniteSide
