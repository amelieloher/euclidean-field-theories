module
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.PJ1

/-!
# Plaquette, helper: the moments of order two and four of linear forms of a Gaussian vector

For `u_k(y) = Σ_j c_k(j) y(π_k(j))` and `y ~ N(0, S)`: `E[u_1 u_2] = B_12` and
`E[u_1 u_2 u_3 u_4] = B_12 B_34 + B_13 B_24 + B_14 B_23`, `B_kl = Σ_{j,j'} c_k(j) c_l(j') S(π_k j, π_l j')`
(from the moments of the coordinates, Fact 2.3(a)).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Plaquette

open YMFlow MeasureTheory ProbabilityTheory

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

theorem integrable_coord4 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j k m : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι => y i * y j * y k * y m) (multivariateGaussian 0 S) := by
  have := Lib.Gaussian.integrable_prod_coord hM hS (Finset.univ : Finset (Fin 4)) ![i, j, k, m]
  simpa [Fin.prod_univ_four, mul_assoc] using this

omit [Fintype ι] [DecidableEq ι] in
theorem lf_mul4 (c1 c2 c3 c4 : J → ℝ) (π1 π2 π3 π4 : J → ι) (y : EuclideanSpace ℝ ι) :
    Lib.Gaussian.lf c1 π1 y * Lib.Gaussian.lf c2 π2 y * Lib.Gaussian.lf c3 π3 y * Lib.Gaussian.lf c4 π4 y =
      ∑ a, ∑ b, ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) *
        (y (π1 a) * y (π2 b) * y (π3 c) * y (π4 d)) := by
  rw [mul_assoc, Lib.Gaussian.lf_mul_lf c1 c2, Lib.Gaussian.lf_mul_lf c3 c4, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => by ring

theorem integrable_lf4 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (c1 c2 c3 c4 : J → ℝ) (π1 π2 π3 π4 : J → ι) :
    Integrable (fun y => Lib.Gaussian.lf c1 π1 y * Lib.Gaussian.lf c2 π2 y * Lib.Gaussian.lf c3 π3 y * Lib.Gaussian.lf c4 π4 y)
      (multivariateGaussian 0 S) := by
  simp_rw [lf_mul4]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
      (integrable_coord4 hM hS _ _ _ _).const_mul _

omit [Fintype ι] [DecidableEq ι] in
theorem bil_mul_bil (S : Matrix ι ι ℝ) (c1 c2 c3 c4 : J → ℝ) (π1 π2 π3 π4 : J → ι) :
    Lib.Gaussian.bil S c1 π1 c2 π2 * Lib.Gaussian.bil S c3 π3 c4 π4 =
      ∑ a, ∑ b, ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) * (S (π1 a) (π2 b) * S (π3 c) (π4 d)) := by
  unfold Lib.Gaussian.bil
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => by ring

theorem integral_lf4 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (c1 c2 c3 c4 : J → ℝ) (π1 π2 π3 π4 : J → ι) :
    ∫ y, Lib.Gaussian.lf c1 π1 y * Lib.Gaussian.lf c2 π2 y * Lib.Gaussian.lf c3 π3 y * Lib.Gaussian.lf c4 π4 y ∂(multivariateGaussian 0 S) =
      Lib.Gaussian.bil S c1 π1 c2 π2 * Lib.Gaussian.bil S c3 π3 c4 π4 + Lib.Gaussian.bil S c1 π1 c3 π3 * Lib.Gaussian.bil S c2 π2 c4 π4 +
        Lib.Gaussian.bil S c1 π1 c4 π4 * Lib.Gaussian.bil S c2 π2 c3 π3 := by
  simp_rw [lf_mul4]
  have hi := fun (i j k m : ι) => integrable_coord4 hM hS i j k m
  have hi3 : ∀ a b c, Integrable (fun y : EuclideanSpace ℝ ι => ∑ d, (c1 a * c2 b * c3 c * c4 d) *
      (y (π1 a) * y (π2 b) * y (π3 c) * y (π4 d))) (multivariateGaussian 0 S) := fun a b c =>
    integrable_finsetSum _ fun d _ => (hi _ _ _ _).const_mul _
  have hi2 : ∀ a b, Integrable (fun y : EuclideanSpace ℝ ι => ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) *
      (y (π1 a) * y (π2 b) * y (π3 c) * y (π4 d))) (multivariateGaussian 0 S) := fun a b =>
    integrable_finsetSum _ fun c _ => hi3 a b c
  have hi1 : ∀ a, Integrable (fun y : EuclideanSpace ℝ ι => ∑ b, ∑ c, ∑ d,
      (c1 a * c2 b * c3 c * c4 d) * (y (π1 a) * y (π2 b) * y (π3 c) * y (π4 d)))
      (multivariateGaussian 0 S) := fun a =>
    integrable_finsetSum _ fun b _ => hi2 a b
  rw [integral_finsetSum _ fun a _ => hi1 a]
  have h1 : ∀ a b c d, ∫ y : EuclideanSpace ℝ ι, (c1 a * c2 b * c3 c * c4 d) *
      (y (π1 a) * y (π2 b) * y (π3 c) * y (π4 d)) ∂(multivariateGaussian 0 S) =
      (c1 a * c2 b * c3 c * c4 d) * (S (π1 a) (π2 b) * S (π3 c) (π4 d) +
        S (π1 a) (π3 c) * S (π2 b) (π4 d) + S (π1 a) (π4 d) * S (π2 b) (π3 c)) := by
    intro a b c d
    rw [integral_const_mul, Lib.Gaussian.integral_coord_mul4 hM hS]
  have h2 : ∀ a, ∫ y : EuclideanSpace ℝ ι, ∑ b, ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) *
      (y (π1 a) * y (π2 b) * y (π3 c) * y (π4 d)) ∂(multivariateGaussian 0 S) =
      ∑ b, ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) * (S (π1 a) (π2 b) * S (π3 c) (π4 d) +
        S (π1 a) (π3 c) * S (π2 b) (π4 d) + S (π1 a) (π4 d) * S (π2 b) (π3 c)) := by
    intro a
    rw [integral_finsetSum _ fun b _ => hi2 a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => hi3 a b c]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun d _ => (hi _ _ _ _).const_mul _]
    exact Finset.sum_congr rfl fun d _ => h1 a b c d
  simp_rw [h2]
  have h12 : ∑ a, ∑ b, ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) * (S (π1 a) (π2 b) * S (π3 c) (π4 d)) =
      Lib.Gaussian.bil S c1 π1 c2 π2 * Lib.Gaussian.bil S c3 π3 c4 π4 := (bil_mul_bil S c1 c2 c3 c4 π1 π2 π3 π4).symm
  have hA : ∑ a, ∑ b, ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) * (S (π1 a) (π3 c) * S (π2 b) (π4 d)) =
      Lib.Gaussian.bil S c1 π1 c3 π3 * Lib.Gaussian.bil S c2 π2 c4 π4 := by
    rw [bil_mul_bil]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by ring
  have hB : ∑ a, ∑ b, ∑ c, ∑ d, (c1 a * c2 b * c3 c * c4 d) * (S (π1 a) (π4 d) * S (π2 b) (π3 c)) =
      Lib.Gaussian.bil S c1 π1 c4 π4 * Lib.Gaussian.bil S c2 π2 c3 π3 := by
    rw [bil_mul_bil]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by ring
  rw [← h12, ← hA, ← hB]
  simp only [mul_add, Finset.sum_add_distrib]

end YMFlow.M1.Plaquette
