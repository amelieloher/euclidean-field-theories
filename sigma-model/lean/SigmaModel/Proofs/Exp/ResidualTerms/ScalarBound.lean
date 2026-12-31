module

public import SigmaModel.Proofs.Exp.ResidualTerms.Scalar
public import SigmaModel.Proofs.Exp.ResidualTerms.Neumann
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The scalar residual budget (L1616–L1619)

The integrated series has the geometric defect gain, with one additional denominator
from the covariance. A fixed integrable majorant suffices for this bound.
-/

public section

namespace SigmaModel.ResidualWalks

open MeasureTheory
open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem scalar_coefficient_le (k : ℕ) :
    |(-1 : ℝ) ^ k / ((k : ℝ) + 1)| ≤ 1 := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  apply div_le_one_of_le₀
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · positivity

theorem scalar_residual_rows (q e B : ℝ) (hq : 1 ≤ q) (he : 0 ≤ e) (he' : e < 1) (hB : 0 ≤ B)
    (C U : ℝ → Finset I → Matrix J J ℝ)
    (hC : ∀ v ≥ 0, RowBound q (C v) (B / (1 + v)))
    (hU : ∀ v ≥ 0, RowBound q (U v) (e / (1 + v)))
    (hInt : ∀ k : ℕ, ∀ R i j,
      IntegrableOn (fun v => (C v R * (-U v R) ^ (k + 1)) i j) (Set.Ioi 0)) :
    let F₀ := fun k : ℕ => fun R => ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) • U 0 R ^ (k + 1)
    let F₁ := fun k : ℕ => fun R i j =>
      ∫ v in Set.Ioi (0 : ℝ), (C v R * (-U v R) ^ (k + 1)) i j
    (∀ R i j, Summable fun k => F₀ k R i j) ∧
    (∀ R i j, Summable fun k => F₁ k R i j) ∧
    RowBound q (fun R i j => (∑' k, F₀ k R i j) + ∑' k, F₁ k R i j)
      ((1 + B * (Real.pi / 2)) * e / (1 - e)) := by
  intro F₀ F₁
  have hU₀ : RowBound q (U 0) e := by simpa using hU 0 le_rfl
  have h₀ (k : ℕ) : RowBound q (F₀ k) (e ^ (k + 1)) := by
    apply ((hU₀.pow hq (k + 1)).smul).mono
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (scalar_coefficient_le k) (pow_nonneg he _)
  let b (k : ℕ) (v : ℝ) := B * e ^ (k + 1) * (1 + v ^ 2)⁻¹
  have hb (k : ℕ) : IntegrableOn (b k) (Set.Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.const_mul _
  have h₁ (k : ℕ) : RowBound q (F₁ k) (B * (Real.pi / 2) * e ^ (k + 1)) := by
    have hrow (v : ℝ) (hv : 0 ≤ v) :
        RowBound q (fun R => C v R * (-U v R) ^ (k + 1)) (b k v) := by
      refine ((hC v hv).mul hq ((hU v hv).neg.pow hq (k + 1))).mono ?_
      dsimp [b]
      rw [div_pow, div_mul_div_comm, ← pow_succ', div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      calc
        1 + v ^ 2 ≤ (1 + v) ^ 2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + v) (by omega)
    have hrowAE : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)),
        RowBound q (fun R => C v R * (-U v R) ^ (k + 1)) (b k v) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
        with v hv
      exact hrow v hv.le
    refine (RowBound.integral _ (zero_le_one.trans hq) _ _ (hb k) (hInt k) hrowAE).mono ?_
    simp only [b, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    exact le_of_eq (by ring)
  have hs : Summable fun k : ℕ => e ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one he he')
  obtain ⟨hs₀, hsum₀⟩ := RowBound.tsum hq F₀ _ hs h₀
  obtain ⟨hs₁, hsum₁⟩ := RowBound.tsum hq F₁ _ (hs.mul_left _) h₁
  refine ⟨hs₀, hs₁, fun i => ?_⟩
  refine ((hsum₀.add (zero_le_one.trans hq) hsum₁) i).trans_eq ?_
  rw [tsum_mul_left]
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one he he']
  ring

end SigmaModel.ResidualWalks
