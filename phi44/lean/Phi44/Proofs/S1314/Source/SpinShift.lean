module

public import Phi44.Statements.S1314.Source
public import Mathlib.Probability.Moments.SubGaussian
import Phi44.Proofs.S1314.Source.BlockShift
import Phi44.Proofs.S1314.Source.GaussianShift
import Phi44.Proofs.S1314.TwoGrad.ShiftLaws

/-! The row displacement in the two Gaussian means of line 4611. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace Phi44.Proofs.Source

/-- Translating the spin field preserves its Gibbs law. -/
public theorem spin_shift_preserving {N : ℕ} [NeZero N] (mass g : ℝ) (a : TorusSite N) :
    MeasurePreserving (torusShiftField a) (torusGibbs N mass g) (torusGibbs N mass g) := by
  let H := gibbsEnergy N mass g
  have he : torusShiftField a = fun φ x => φ (x + -a) := by
    funext φ x
    simp only [torusShiftField, sub_eq_add_neg]
  have hH (φ : TorusField N) : H (fun x => φ (x + -a)) = H φ := by
    simp only [H, gibbsEnergy, torusGrad]
    simpa only [add_right_comm] using
      Fintype.sum_equiv (Equiv.addRight (-a)) _ (fun x =>
        1 / 2 * ∑ i, (φ (x + unitSite i) - φ x) ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4)
        (fun x => by dsimp; simp only [add_right_comm x])
  exact ⟨by rw [he]; fun_prop, by rw [he]; exact TwoGrad.gibbsLaw_map_shift (-a) H H hH⟩

/-- The change of one entry of the Gaussian conditional mean under
an axial shift is subgaussian at scale m / ℓ_j. -/
public theorem spinBlock_mean_difference_subGaussian (hDom : TorusGaussianDomination.Stmt)
    (Ch : ObservationChain) (hOdd : Odd Ch.b) (hg : 0 < Ch.g) (hEven : Even (Ch.side 0))
    (hSide : 4 ≤ Ch.side 0) (j : ℕ) (hj : j ≤ Ch.M) (hN : 1 < Ch.side j)
    (m : ℕ) (l : Fin 4) (y : TorusSite (Ch.side j)) :
    let a : TorusSite (Ch.side 0) := m • unitSite l
    let B := Ch.spinBlockSum j hj
    let ℓ := (Ch.b : ℝ) ^ j
    let σ := (m : ℝ) / ℓ
    HasSubgaussianMGF
      (fun φ => ((B *ᵥ torusShiftField a φ) y - (B *ᵥ φ) y) / ℓ)
      ⟨σ ^ 2, sq_nonneg σ⟩ (torusGibbs (Ch.side 0) Ch.mass Ch.g) := by
  intro a B ℓ σ
  have hℓ : 0 < ℓ := by exact pow_pos (Nat.cast_pos.mpr Ch.b_pos) j
  let r (x : TorusSite (Ch.side 0)) := B y (x + a)
  have hr : ∑ x, r x ^ 2 ≤ 1 := by
    have hh : ∑ x, r x ^ 2 = ∑ x, B y x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => B y x ^ 2)
    rw [hh]
    exact spinBlockSum_row_sq_le_one Ch hOdd j hj hN y
  have hSub : HasSubgaussianMGF
      (fun φ => (fun x => (r (x - a) - r x) / ℓ) ⬝ᵥ φ)
      ⟨σ ^ 2, sq_nonneg σ⟩ (torusGibbs (Ch.side 0) Ch.mass Ch.g) :=
    axialDifference_subGaussian hDom hEven hSide hg r l m hℓ
      ((mul_le_mul_of_nonneg_left hr (sq_nonneg σ)).trans_eq (mul_one _))
  apply hSub.neg.congr
  apply Filter.Eventually.of_forall
  intro φ
  change -((fun x => (r (x - a) - r x) / ℓ) ⬝ᵥ φ) =
    ((B *ᵥ torusShiftField a φ) y - (B *ᵥ φ) y) / ℓ
  have hshift : (B *ᵥ torusShiftField a φ) y = ∑ x, r x * φ x := by
    calc
      _ = ∑ x, B y (x + a) * φ (x + a - a) :=
        (Equiv.sum_comp (Equiv.addRight a) (fun x => B y x * φ (x - a))).symm
      _ = _ := by simp only [add_sub_cancel_right, r]
  rw [hshift]
  simp only [Matrix.mulVec, dotProduct, r, sub_add_cancel, div_eq_mul_inv,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

end Phi44.Proofs.Source
