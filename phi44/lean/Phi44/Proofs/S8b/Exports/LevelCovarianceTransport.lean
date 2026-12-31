module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S8b.Exports.CovarianceSymbol
import Phi44.Proofs.S8b.Exports.ReferenceSymbol
import Phi44.Proofs.S8b.Exports.TransportedVariance
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-!
# Transported covariance error of a retained level

Use the row bound of the reference conditional mean to compare
the expected centered square in Proposition 8.22, paper line 2642.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix

/-- The factor from the squared conditional-mean row cancels the scale
factor in the definition of the transported-variance error. -/
public theorem exports_level_covariance_transport {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {H : TorusField N → ℝ} (hH : ∀ a : TorusSite N, ∀ φ : TorusField N,
      H (fun x => φ (x + a)) = H φ)
    (hL : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 (gibbsLaw H))
    {D : ℝ} :
    let J := condMean b 0 m N ν t
    let V := fun j => (sqNorm (gibbsLaw H) (wave j)).toReal
    let W := fun j => (convSymbol (refCov b m N ν t) j).re
    (∀ x, ∑ y, |J x y| ≤ D * ((b : ℝ) ^ m)⁻¹) →
    ∀ x, ((b : ℝ) ^ m) ^ 2 *
        |(∫ φ, (J *ᵥ φ) x ^ 2 ∂gibbsLaw H) - levelZeroCov b m N ν t x x| ≤
      D ^ 2 * (((N : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q|) := by
  intro J V W hrow x
  let A := refCov b m N ν t
  let δ := ((N : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q|
  let L := (b : ℝ) ^ m
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hc : levelZeroCov b m N ν t x x = J x ⬝ᵥ (A *ᵥ J x) := by
    change (J * A * Jᵀ) x x = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have hv := exports_transported_variance_error torusFourier hL A V W
    (fun j y => exports_gibbs_covariance_symbol hH hL j y)
    (fun j y => (exports_reference_symbol ha hb ho hN m hν ht j).2.1 y) (J x)
  change |(∫ φ, (J *ᵥ φ) x ^ 2 ∂gibbsLaw H) - J x ⬝ᵥ (A *ᵥ J x)| ≤
    (∑ y, |J x y|) ^ 2 * δ at hv
  rw [hc]
  calc
    _ ≤ L ^ 2 * ((∑ y, |J x y|) ^ 2 * δ) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ ≤ L ^ 2 * ((D * L⁻¹) ^ 2 * δ) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hrow x) 2)
          (by dsimp [δ]; positivity)) (sq_nonneg _)
    _ = _ := by
      change L ^ 2 * ((D * L⁻¹) ^ 2 * δ) = D ^ 2 * δ
      field_simp [hLpos.ne']

end Phi44.Proofs
