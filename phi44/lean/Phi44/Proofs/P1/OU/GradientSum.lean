module

public import Phi44.Proofs.P1.OU.GradientParseval
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Diagonal gradient energies of the slow sums

The gradients of normalized responses and their differences retain the
same momentum characters. Their integrated energies add diagonally,
both in the bracket mean at line 4962 and in the comparison at line 4965.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- An integrated sum of squared component norms is the finite field
energy whenever each component belongs to L². -/
public theorem ou_integral_gradient_sq {ι κ : Type*} [Fintype κ] {μ : Measure (ι → ℝ)}
    (G : (ι → ℝ) → κ → ℂ) (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) :
    (∫ φ, ∑ i, ‖G φ i‖ ^ 2 ∂μ) = (sqNormField μ G).toReal := by
  have hI (i : κ) : Integrable (fun φ => ‖G φ i‖ ^ 2) μ := by
    simp only [pow_two]
    change Integrable ((fun φ => ‖G φ i‖) * fun φ => ‖G φ i‖) μ
    exact (hG i).norm.integrable_mul (hG i).norm
  have hsum : Integrable (fun φ => ∑ i, ‖G φ i‖ ^ 2) μ :=
    integrable_finsetSum _ (fun i _ => hI i)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum.aestronglyMeasurable, sqNormField]
  congr 1
  apply lintegral_congr
  intro φ
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun i : κ => ‖G φ i‖ ^ 2) (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}

/-- Parseval for a sum of sector gradients in the field energy of
the response definitions. -/
public theorem ou_sector_gradient_sq_sum
    (hShift : ∀ x : TorusSite L, MeasurePreserving (fun (φ : TorusField L) y => φ (y + x)) μ μ)
    (J : Finset (TorusSite L)) (U : TorusSite L → TorusField L → ℂ)
    (hU : ∀ j ∈ J, MemLp (U j) 2 μ)
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hG : ∀ j ∈ J, ∀ x, ∀ᵐ φ ∂μ,
      G j φ x = Complex.exp (wavePhase j x * Complex.I) * torusShift L x (U j) φ)
    (c : TorusSite L → ℂ) :
    (∫ φ, ∑ x, ‖∑ j ∈ J, c j * G j φ x‖ ^ 2 ∂μ) =
      ∑ j ∈ J, ‖c j‖ ^ 2 * (sqNormField μ (G j)).toReal := by
  have hGmem (j : TorusSite L) (hj : j ∈ J) (x : TorusSite L) :
      MemLp (fun φ => G j φ x) 2 μ := by
    have he : (fun φ => G j φ x) =ᵐ[μ] fun φ =>
        Complex.exp (wavePhase j x * Complex.I) * torusShift L x (U j) φ := hG j hj x
    exact (((hU j hj).comp_measurePreserving (hShift x)).const_mul _).ae_eq he.symm
  have hsingle (j : TorusSite L) (hj : j ∈ J) :
      (sqNormField μ (G j)).toReal =
        (Fintype.card (TorusSite L) : ℝ) * lpNorm (U j) 2 μ ^ 2 := by
    rw [← ou_integral_gradient_sq _ (hGmem j hj)]
    have h := ou_phased_gradient_parseval hShift {j} U
      (fun k hk => hU k ((Finset.mem_singleton.mp hk).symm ▸ hj)) G
      (fun k hk => hG k ((Finset.mem_singleton.mp hk).symm ▸ hj))
    simpa only [Finset.sum_singleton] using h
  have hphase (j : TorusSite L) (hj : j ∈ J) (x : TorusSite L) :
      ∀ᵐ φ ∂μ, c j * G j φ x =
        Complex.exp (wavePhase j x * Complex.I) * torusShift L x (fun ψ => c j * U j ψ) φ := by
    filter_upwards [hG j hj x] with φ h
    rw [h, mul_left_comm]
    rfl
  rw [ou_phased_gradient_parseval hShift J (fun j => c j • U j)
      (fun j hj => (hU j hj).const_smul _) (fun j φ x => c j * G j φ x) hphase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [lpNorm_const_smul, coe_nnnorm, mul_pow, hsingle j hj]
  ring

end Phi44.Proofs
