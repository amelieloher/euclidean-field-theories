module

public import Phi44.Proofs.S8a.Wick.Vertices
public import Phi44.Proofs.S8a.Wick.Jets
import Mathlib.Tactic.Ring

/-! Extracting the homogeneous terms of the averaged variance and
covariance in paper lines 1919–1927. -/

open Finset Matrix MeasureTheory MvPolynomial
open scoped ContDiff

namespace Phi44.Proofs.StepWick

variable {X : Type*} [Fintype X] {N : ℕ} [NeZero N]

/-- Difference between the entrywise powers of two covariance kernels. -/
@[expose] public noncomputable def powerDrop (B D : Matrix X X ℝ) (j : ℕ) : Matrix X X ℝ :=
  Matrix.of fun x y => B x y ^ j - D x y ^ j

/-- The two homogeneous powers and their cross-covariance coefficient. -/
@[expose] public noncomputable def powerSum (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ)
    (p q : ℕ) (z : TorusField N) : ℝ :=
  ∑ x, ∑ y, D x y * twoPowers (row (J x)) (row (J y)) p q z

public theorem powerSum_smooth (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ) (p q : ℕ) :
    ContDiff ℝ ∞ (powerSum J D p q) :=
  ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
    contDiff_const.mul (twoPowers_smooth (row (J x)) (row (J y)) p q)

public theorem jet_powerSum (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ) (k p q : ℕ)
    (z : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (powerSum J D p q) z xs =
      ∑ x, ∑ y, D x y * derivEntry k (twoPowers (row (J x)) (row (J y)) p q) z xs := by
  unfold powerSum
  rw [jet_sum (univ : Finset X) (fun x z => ∑ y, D x y * twoPowers (row (J x)) (row (J y)) p q z)
    (fun x _ => ContDiff.sum fun y _ =>
    contDiff_const.mul (twoPowers_smooth (row (J x)) (row (J y)) p q))]
  refine sum_congr rfl fun x _ => ?_
  rw [jet_sum (univ : Finset X) (fun y z => D x y * twoPowers (row (J x)) (row (J y)) p q z)
    (fun y _ => contDiff_const.mul (twoPowers_smooth (row (J x)) (row (J y)) p q))]
  exact sum_congr rfl fun y _ => jet_mul _ (twoPowers_smooth (row (J x)) (row (J y)) p q) _ _ _

public theorem powerSum_jet_zero (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ)
    (k p q : ℕ) (hk : k ≠ p + q) (xs : Fin k → TorusSite N) :
    derivEntry k (powerSum J D p q) 0 xs = 0 := by
  rw [jet_powerSum]
  have h (x y : X) : derivEntry k (twoPowers (row (J x)) (row (J y)) p q) 0 xs = 0 := by
    rcases lt_or_gt_of_ne hk with hl | hh
    · exact twoPowers_low _ _ _ _ _ hl _
    · exact twoPowers_high _ _ _ _ _ hh _ _
  simp only [h, mul_zero, sum_const_zero]

public theorem vertexDrop44_jet (J : Matrix X (TorusSite N) ℝ) (B D : Matrix X X ℝ)
    (k : ℕ) (xs : Fin k → TorusSite N) :
    derivEntry k (vertexDrop 4 4 J 0 B D) 0 xs =
      16 * derivEntry k (powerSum J (powerDrop B D 1) 3 3) 0 xs +
      72 * derivEntry k (powerSum J (powerDrop B D 2) 2 2) 0 xs +
      96 * derivEntry k (powerSum J (powerDrop B D 3) 1 1) 0 xs +
      24 * derivEntry k (powerSum J (powerDrop B D 4) 0 0) 0 xs := by
  have he (z : TorusField N) : vertexDrop 4 4 J 0 B D z =
      16 * powerSum J (powerDrop B D 1) 3 3 z + 72 * powerSum J (powerDrop B D 2) 2 2 z +
        96 * powerSum J (powerDrop B D 3) 1 1 z + 24 * powerSum J (powerDrop B D 4) 0 0 z := by
    simp only [vertexDrop, powerSum, drop44, Matrix.zero_apply, hermite_three, hermite_two,
      sub_zero, powerDrop, of_apply, twoPowers, pow_one, pow_zero, mul_one, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    exact sum_congr rfl fun y _ => by ring
  rw [funext he]
  generalize he₁ : powerSum J (powerDrop B D 1) 3 3 = F₁
  generalize he₂ : powerSum J (powerDrop B D 2) 2 2 = F₂
  generalize he₃ : powerSum J (powerDrop B D 3) 1 1 = F₃
  generalize he₄ : powerSum J (powerDrop B D 4) 0 0 = F₄
  have h₁ : ContDiff ℝ ∞ F₁ := he₁ ▸ powerSum_smooth ..
  have h₂ : ContDiff ℝ ∞ F₂ := he₂ ▸ powerSum_smooth ..
  have h₃ : ContDiff ℝ ∞ F₃ := he₃ ▸ powerSum_smooth ..
  have h₄ : ContDiff ℝ ∞ F₄ := he₄ ▸ powerSum_smooth ..
  have h₁' : ContDiff ℝ ∞ (fun z => 16 * F₁ z) := contDiff_const.mul h₁
  have h₂' : ContDiff ℝ ∞ (fun z => 72 * F₂ z) := contDiff_const.mul h₂
  have h₃' : ContDiff ℝ ∞ (fun z => 96 * F₃ z) := contDiff_const.mul h₃
  have h₄' : ContDiff ℝ ∞ (fun z => 24 * F₄ z) := contDiff_const.mul h₄
  rw [jet_add _ _ ((h₁'.add h₂').add h₃') h₄', jet_add _ _ (h₁'.add h₂') h₃',
    jet_add _ _ h₁' h₂', jet_mul _ h₁, jet_mul _ h₂, jet_mul _ h₃, jet_mul _ h₄]

public theorem vertexDrop24_jet_two (J : Matrix X (TorusSite N) ℝ) (B D : Matrix X X ℝ)
    (xs : Fin 2 → TorusSite N) :
    derivEntry 2 (vertexDrop 2 4 J 0 B D) 0 xs =
      12 * derivEntry 2 (powerSum J (powerDrop B D 2) 0 2) 0 xs := by
  have he (z : TorusField N) : vertexDrop 2 4 J 0 B D z =
      8 * powerSum J (powerDrop B D 1) 1 3 z + 12 * powerSum J (powerDrop B D 2) 0 2 z := by
    simp only [vertexDrop, powerSum, drop24, Matrix.zero_apply, hermite_three, hermite_two,
      sub_zero, powerDrop, of_apply, twoPowers, pow_one, pow_zero, one_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    exact sum_congr rfl fun y _ => by ring
  rw [funext he]
  have h₁ := powerSum_smooth J (powerDrop B D 1) 1 3
  have h₂ := powerSum_smooth J (powerDrop B D 2) 0 2
  rw [jet_add _ _ (contDiff_const.mul h₁) (contDiff_const.mul h₂), jet_mul _ h₁, jet_mul _ h₂,
    powerSum_jet_zero _ _ _ _ _ (by decide), mul_zero, zero_add]

/-- The averaged derivatives can be computed as derivatives at zero after
the second Gaussian integration. -/
public theorem vertexDrop_average_jet
    (C₀ : Matrix (TorusSite N) (TorusSite N) ℝ) (hC : C₀.PosDef)
    (J : Matrix X (TorusSite N) ℝ) (B D : Matrix X X ℝ) (a : ℝ)
    (n : ℕ) (hn : n = 2 ∨ n = 4) (k : ℕ) (xs : Fin k → TorusSite N) :
    let A := J * C₀ * Jᵀ
    let F := fun z => a * vertexDrop n 4 J A B D z
    Integrable (fun z => derivEntry k F z xs) (centered C₀) ∧
    (∫ z, derivEntry k F z xs ∂centered C₀) =
      a * derivEntry k (vertexDrop n 4 J 0 (B + A) (D + A)) 0 xs := by
  intro A F
  let P := MvPolynomial.C a * vertexDropPoly n 4 J A B D
  have hF (z : TorusField N) : eval z P = F z := by
    simp only [P, map_mul, eval_C, eval_vertexDropPoly, F]
  have hh := polynomial_average_deriv (centered C₀) P k 0 xs
  simp only [hF, zero_add] at hh
  refine ⟨hh.1, hh.2.symm.trans ?_⟩
  have he (y : TorusField N) : (∫ z, F (y + z) ∂centered C₀) =
      a * vertexDrop n 4 J 0 (B + A) (D + A) y := by
    simp only [F, integral_const_mul]
    congr 1
    exact averaged_vertexDrop C₀ hC J B D n hn y
  rw [funext he, jet_mul]
  simpa only [eval_vertexDropPoly] using polynomial_smooth (vertexDropPoly n 4 J 0 (B + A) (D + A))

end Phi44.Proofs.StepWick
