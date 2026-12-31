module

public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Mixed-norm estimates for the weighted edge correction in L4277–L4284. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.LiftLag

open Bg.MixedNorm (squareNorm)

theorem squareNorm_add {Ω I E : Type} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    (f g : I → Ω → E) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) μ) :
    squareNorm μ p (f + g) ≤ squareNorm μ p f + squareNorm μ p g := by
  let F : Fin 2 → I → Ω → E := ![f, g]
  have hF (j : Fin 2) (i : I) : MemLp (F j i) (ENNReal.ofReal p) μ := by
    fin_cases j
    · exact hf i
    · exact hg i
  simpa [F, Fin.sum_univ_two] using
    Bg.MixedNorm.proof.1 Ω I (Fin 2) E μ p F hp hF

private theorem norm_of_nonneg_vector {I : Type} [Fintype I]
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ = Real.sqrt (∑ i, v i ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hv i)]

/-- A norm-level Schur bound with a sum of two entrywise budgets. -/
theorem schur_two_moments {Ω I J E F : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure Ω) (p q : ℝ) (K : J → I → ℝ≥0)
    (f : I → Ω → E) (g : J → Ω → F) {a b C D : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : ∀ j, ∑ i, (K j i : ℝ) ≤ a) (hc : ∀ i, ∑ j, (K j i : ℝ) ≤ b)
    (h : ∀ j, lpNorm (g j) (ENNReal.ofReal p) μ ≤
      ∑ i, (K j i : ℝ) * (C * lpNorm (f i) (ENNReal.ofReal p) μ +
        D * lpNorm (f i) (ENNReal.ofReal q) μ)) :
    squareNorm μ p g ≤ Real.sqrt (a * b) *
      (C * squareNorm μ p f + D * squareNorm μ q f) := by
  let u : I → ℝ := fun i => C * lpNorm (f i) (ENNReal.ofReal p) μ
  let v : I → ℝ := fun i => D * lpNorm (f i) (ENNReal.ofReal q) μ
  have hu (i : I) : 0 ≤ u i := mul_nonneg hC lpNorm_nonneg
  have hv (i : I) : 0 ≤ v i := mul_nonneg hD lpNorm_nonneg
  have hs := Bg.MixedNorm.proof.2.2.2.1 Ω I J F μ p K (u + v) g a b ha h hr hc
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  calc
    _ = ‖(WithLp.toLp 2 (u + v) : EuclideanSpace ℝ I)‖ :=
      (norm_of_nonneg_vector _ fun i => add_nonneg (hu i) (hv i)).symm
    _ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ I)‖ + ‖(WithLp.toLp 2 v :
        EuclideanSpace ℝ I)‖ := by
      rw [WithLp.toLp_add]
      exact norm_add_le _ _
    _ = _ := by
      rw [norm_of_nonneg_vector _ hu, norm_of_nonneg_vector _ hv]
      simp only [u, v, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hC, Real.sqrt_sq hD, squareNorm]

end SigmaModel.LiftLag
