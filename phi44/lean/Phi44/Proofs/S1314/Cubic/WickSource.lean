module

public import Phi44.Proofs.S1314.Cubic.WickTensor
public import Phi44.Defs.S8b.Waves
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The kernel of the zero-momentum Wick source

The variance subtracted in the Wick power of a row of the conditional
mean is the corresponding diagonal entry of `J C Jᵀ`. This gives the
three-index source kernel from lines 4845–4851.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

variable {X Y : Type} [Fintype X] [Fintype Y]

@[expose] public def cubicRankOne (a : X → ℝ) (ijk : X × X × X) : ℝ :=
  a ijk.1 * a ijk.2.1 * a ijk.2.2

private theorem cubic_triple_sum (a b c : X → ℝ) :
    (∑ i, ∑ j, ∑ k, a i * b j * c k) = (∑ i, a i) * (∑ j, b j) * ∑ k, c k := by
  simp only [← mul_sum, ← sum_mul]

/-- A rank-one coefficient tensor gives the Wick power of the
corresponding linear form. -/
public theorem cubic_wickTensor_rankOne (C : Matrix X X ℝ) (a φ : X → ℝ) :
    cubicWickTensor C (cubicRankOne a) φ =
      (a ⬝ᵥ φ) ^ 3 - 3 * (a ⬝ᵥ C *ᵥ a) * (a ⬝ᵥ φ) := by
  have he (i j k : X) : a i * a j * a k * wickProduct (fun x y => C x y) 3 ![i, j, k] φ =
      (a i * φ i) * (a j * φ j) * (a k * φ k) -
      (a i * (C i j * a j)) * (a k * φ k) -
      (a i * (C i k * a k)) * (a j * φ j) -
      (a j * (C j k * a k)) * (a i * φ i) := by
    have hw : wickProduct (fun x y => C x y) 3 ![i, j, k] φ = _ :=
      cubic_wick_three C i j k φ
    rw [hw]
    ring
  change (∑ p : X × X × X, a p.1 * a p.2.1 * a p.2.2 *
    wickProduct (fun x y => C x y) 3 ![p.1, p.2.1, p.2.2] φ) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, he, sum_sub_distrib]
  rw [cubic_triple_sum]
  have h₁ : (∑ i, ∑ j, ∑ k, (a i * (C i j * a j)) * (a k * φ k)) =
      (a ⬝ᵥ C *ᵥ a) * (a ⬝ᵥ φ) := by
    simp only [← mul_sum, ← sum_mul, mulVec, dotProduct]
  have h₂ : (∑ i, ∑ j, ∑ k, (a i * (C i k * a k)) * (a j * φ j)) =
      (a ⬝ᵥ C *ᵥ a) * (a ⬝ᵥ φ) := by
    simp_rw [sum_comm (f := fun j k => (a _ * (C _ k * a k)) * (a j * φ j))]
    exact h₁
  have h₃ : (∑ i, ∑ j, ∑ k, (a j * (C j k * a k)) * (a i * φ i)) =
      (a ⬝ᵥ C *ᵥ a) * (a ⬝ᵥ φ) := by
    rw [sum_comm]
    simp_rw [sum_comm (f := fun i k => (a _ * (C _ k * a k)) * (a i * φ i))]
    exact h₁
  simp only [h₁, h₂, h₃, dotProduct]
  ring

@[expose] public noncomputable def cubicSourceKernel (J : Matrix Y X ℝ) (v : Y → ℝ)
    (ijk : X × X × X) : ℝ :=
  ∑ x, v x * cubicRankOne (J x) ijk

/-- A sum of Wick powers with row weights is given by the corresponding
sum of three-index rank-one tensors. -/
public theorem cubic_wickTensor_source (C : Matrix X X ℝ) (J : Matrix Y X ℝ) (v : Y → ℝ) (φ : X → ℝ) :
    cubicWickTensor C (cubicSourceKernel J v) φ =
      ∑ x, v x * ((J *ᵥ φ) x ^ 3 - 3 * (J * C * Jᵀ) x x * (J *ᵥ φ) x) := by
  unfold cubicWickTensor cubicSourceKernel
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hrow : (J * C * Jᵀ) x x = J x ⬝ᵥ C *ᵥ J x := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hrow]
  change _ = v x * ((J x ⬝ᵥ φ) ^ 3 - 3 * (J x ⬝ᵥ C *ᵥ J x) * (J x ⬝ᵥ φ))
  rw [← cubic_wickTensor_rankOne C (fun y => J x y) φ]
  unfold cubicWickTensor
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Formula (4769) before substituting the constant row sum from
`GaussianReference.Stmt`. -/
public theorem cubic_zero_wave_source {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ)
    (ν t : ℝ) (φ : TorusField N) :
    let J := condMean b 0 m N ν t
    let C := refCov b m N ν t
    wickCube b m N ν t 0 φ = (cubicWickTensor C
      (cubicSourceKernel J (fun x => ((N : ℝ) ^ 2)⁻¹ * (J *ᵥ fun _ => 1) x)) φ : ℂ) := by
  intro J C
  rw [cubic_wickTensor_source]
  unfold wickCube
  have hc : ∀ y : TorusSite N, waveCoeff (0 : TorusSite N) y = (((N : ℝ) ^ 2)⁻¹ : ℝ) := by
    intro y
    simp [waveCoeff, wavePhase]
  simp only [hc, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]
  refine sum_congr rfl fun x _ => ?_
  simp only [mulVec, dotProduct, mul_one, Complex.ofReal_sum, mul_sum, sum_mul]
  rfl

end Phi44.Proofs
