module

public import SigmaModel.Proofs.Spin.Source.GaussianPolynomial
public import SigmaModel.Proofs.Spin.Source.Insertion
public import SigmaModel.Proofs.Spin.Source.Parity
public import SigmaModel.Proofs.Spin.Source.HarmonicCoefficients

/-!
# Harmonic coefficients as vector polynomials
L3479–L3489. The scalar coefficient bounds give tensor-valued moment
bounds, and the longitudinal odd terms vanish as homogeneous polynomials.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory
open scoped RealInnerProductSpace

/-- Collect the ordered scalar coefficient families of the tensor components. -/
@[expose] noncomputable def vectorWickEval {I : Type} [Fintype I] {n l m : ℕ}
    (A : (Fin l → Fin n) → (Fin m → I) → ℝ) (z : I → ℝ) : Tensor n l :=
  WithLp.toLp 2 fun j => spinWickEval (A j) z

/-- A homogeneous monomial has the expected scaling. -/
theorem wickEval_smul {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (t : ℝ) (z : I → ℝ) :
    spinWickEval A (t • z) = t ^ m * spinWickEval A z := by
  unfold spinWickEval
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem vectorWickEval_smul {I : Type} [Fintype I] {n l m : ℕ}
    (A : (Fin l → Fin n) → (Fin m → I) → ℝ) (t : ℝ) (z : I → ℝ) :
    vectorWickEval A (t • z) = t ^ m • vectorWickEval A z := by
  ext j
  exact wickEval_smul (A j) t z

theorem site_scaling_small {X : Type} [Fintype X] {n : ℕ} (σ : ℝ)
    (hσ : 0 < σ) (z : X × Fin n → ℝ) :
    ∃ t : ℝ, 0 < t ∧
      ∀ x, ‖(WithLp.toLp 2 fun j : Fin n => (t • z) (x,j) : Amb n)‖ < σ ^ 20 := by
  let N := ∑ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let t := σ ^ 20 / (2 * (1 + N))
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t, ht, fun x => ?_⟩
  have he : (WithLp.toLp 2 fun j : Fin n => (t • z) (x,j) : Amb n) =
      t • (WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n) := rfl
  rw [he, norm_smul, Real.norm_of_nonneg ht.le]
  have hle : ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ N := by
    dsimp only [N]
    exact Finset.single_le_sum
      (f := fun y => ‖(WithLp.toLp 2 fun j : Fin n => z (y,j) : Amb n)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
  refine (mul_le_mul_of_nonneg_left hle ht.le).trans_lt ?_
  dsimp only [t]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [pow_pos hσ 20, mul_nonneg (pow_nonneg hσ.le 20) hN]

/-- The parity estimate extends from the region of coefficient identification to
the entire polynomial by positive rescaling. -/
theorem odd_vectorWickEval_parallel {X : Type} [Fintype X] {n l m : ℕ}
    (hn : 2 ≤ n) (hm : Odd m) (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (p : X → ℝ) (A : (Fin l → Fin n) → (Fin m → X × Fin n) → ℝ)
    (hA : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A j) z = spinHarmonicJet (l := l) e σ p m z j)
    (z : X × Fin n → ℝ) : inner ℝ (vectorWickEval A z) (harmonic l (e : Amb n)) = 0 := by
  obtain ⟨t, ht, hz⟩ := site_scaling_small σ hσ z
  have he : vectorWickEval A (t • z) = spinHarmonicJet (l := l) e σ p m (t • z) := by
    ext j
    exact hA j _ hz
  have H := harmonic_jet_odd_parallel (l := l) hn e σ p m hm (t • z)
  rw [← he, vectorWickEval_smul, real_inner_smul_left] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_pos ht m).ne'

end SigmaModel.SpinSource
