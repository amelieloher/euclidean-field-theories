module

public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.Foundations.BrascampLieb.Main
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy

/-!
# The inequality of Brascamp and Lieb at small lengths

Paper `paper/phi44eps.tex`, lines 5859–5867. The target is `brascampLiebPoincare`: if `-J ≥ 1`, then `var(F) ≤ 𝔼[|∂F|²]` at every source, by `BrascampLieb.Stmt` with `M = 1`. On a torus the matrix `-J = A + λ + D_r` has
entries `≤ 0` off the diagonal and the row sums `d_r + λ`, so `-J ≥ d_r + λ`, and this is at least one if `d_r ≥ 1 + |λ|` (`posSemidef_torusMatrix`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

/-- **The inequality of Brascamp and Lieb with the Hessian at least one** (`Phi44Eps.BrascampLiebPoincare.Stmt`; paper, line 5867). -/
theorem brascampLiebPoincare : Phi44Eps.BrascampLiebPoincare.Stmt := by
  intro X _ _ g b J h hg hg' hJ F
  have hs : J.IsSymm := by
    have h1 := hJ.isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_one, sub_left_inj, neg_inj] at h1
    exact h1
  obtain ⟨hU, hlaw, -, hH, -⟩ := spinEnergy X g b J h hg hg' hs
  have hp : IsProbabilityMeasure (gibbsMeasure (Phi44Eps.spinEnergy g b J h)) := hU.isProbabilityMeasure
  have hb : HessianBoundedBelow 1 (Phi44Eps.spinEnergy g b J h) := fun φ => by
    have h1 : (Matrix.diagonal fun x => 3 * g.toReal * φ x ^ 2).PosSemidef := Matrix.PosSemidef.diagonal fun x => by positivity
    have h2 := h1.add hJ
    rwa [hH, show Matrix.diagonal (fun x => 3 * g.toReal * φ x ^ 2) - J - 1 = Matrix.diagonal (fun x => 3 * g.toReal * φ x ^ 2) + (-J - 1) by abel]
  obtain ⟨h1, h2, h3⟩ := FormDomain.hasFormGradient_testFunction (μ := gibbsMeasure (Phi44Eps.spinEnergy g b J h)) F
  have h4 := (brascampLieb X _ 1 Matrix.PosDef.one hU.contDiff hb hp).2 _ _ h3
  rw [variance_congr h1.coeFn_toLp] at h4
  rw [hlaw]
  refine h4.trans_eq (integral_congr_ae ?_)
  filter_upwards [h2.coeFn_toLp] with φ hφ
  simp only [hφ, inv_one, Matrix.one_mulVec, FormDomain.gradE, dotProduct, pow_two]

namespace Poincare

variable {N : ℕ} [NeZero N] {ε lam r : ℝ}

/-- At lengths with `d_r ≥ 1 + |λ|` the quadratic part of the energy is at least one (paper, lines 5861–5865). -/
theorem posSemidef_torusMatrix (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) (hd : 1 + |lam| ≤ cutMass ε r) : (-(torusMatrix N ε lam (torusCutKernel N ε r)) - 1).PosSemidef := by
  have hJ := ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) hε lam hr
  have hJ0 := ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) hε 0 hr
  set J := torusMatrix N ε 0 (torusCutKernel N ε r) with hJdef
  obtain ⟨hA, hD⟩ := (kernelRowSums ε hε).2.2.2 N
  have hrow (x : TorusSite N) : ∑ y, J x y = -cutMass ε r := by
    have h1 (k : TorusSite N → ℝ) : ∑ y, k (x - y) = ∑ y, k y := Equiv.sum_comp (Equiv.subLeft x) k
    simp only [hJdef, torusMatrix, ite_self, add_zero, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [h1, h1, hA, (hD r hr).2, zero_add]
  have e (x y : TorusSite N) : torusMatrix N ε lam (torusCutKernel N ε r) x y = J x y - if x = y then lam else 0 := by
    simp only [hJdef, torusMatrix, ite_self]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun φ => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_one, hJ.1]
  -- `∑ J(x,y) (φ(x) - φ(y))² ≥ 0`
  have h0 : 0 ≤ ∑ x, ∑ y, J x y * (φ x - φ y) ^ 2 := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · exact mul_nonneg (hJ0.2 x y hxy) (sq_nonneg _)
  have h1 : ∑ x, ∑ y, J x y * φ x ^ 2 = -cutMass ε r * ∑ x, φ x ^ 2 := by
    simp only [← Finset.sum_mul, hrow, ← Finset.mul_sum]
  have h2 : ∑ x, ∑ y, J x y * φ y ^ 2 = -cutMass ε r * ∑ x, φ x ^ 2 := by
    rw [← h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hJ0.1.apply]
  have h3 : ∑ x, ∑ y, J x y * (φ x - φ y) ^ 2 = ∑ x, ∑ y, J x y * φ x ^ 2 + ∑ x, ∑ y, J x y * φ y ^ 2 - 2 * ∑ x, ∑ y, J x y * φ x * φ y := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h4 : star φ ⬝ᵥ ((-(torusMatrix N ε lam (torusCutKernel N ε r)) - 1) *ᵥ φ) = lam * ∑ x, φ x ^ 2 - ∑ x, φ x ^ 2 - ∑ x, ∑ y, J x y * φ x * φ y := by
    rw [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_neg]
    have h5 : φ ⬝ᵥ (torusMatrix N ε lam (torusCutKernel N ε r) *ᵥ φ) = ∑ x, ∑ y, J x y * φ x * φ y - lam * ∑ x, φ x ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, e, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      · exact Finset.sum_congr rfl fun x _ => by ring
    rw [h5]
    simp only [dotProduct, pow_two]
    ring
  rw [h4]
  have h6 : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_right (show 1 - lam ≤ cutMass ε r by linarith [neg_abs_le lam]) h6
  linarith

end Poincare

end Phi44Eps.Proofs
