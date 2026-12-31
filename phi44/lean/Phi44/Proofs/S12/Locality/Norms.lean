module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.OneForm.L2Calculus

/-! Conversion between integrated squared norms and the finite lower integrals of Lemma 12.5. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A component in the form domain has a finite squared norm. -/
public theorem locality_norm_sq (f : X → ℂ) (hf : MemLp f 2 μ) :
    (∫⁻ φ, ‖f φ‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ φ, ‖f φ‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (OneForm.integrableNormSq hf) (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The sum of the component squared norms equals the squared field norm. -/
public theorem locality_field_sq [Fintype I] (v : X → I → ℂ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    (∫⁻ φ, ∑ i, ‖v φ i‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ φ, ∑ i, ‖v φ i‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hv i))
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply lintegral_congr
  intro φ
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {L : ℕ} [NeZero L]

/-- The tail is a finite sum of real squared norms for a square-integrable tensor. -/
public theorem locality_far_sq {μ : Measure (TorusField L)}
    (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (hU : ∀ i j, MemLp (fun φ => U φ i j) 2 μ) (d : ℝ) :
    farNormSq μ U d = ENNReal.ofReal
      (∑ i, ∑ j, if d < torusDist i j then ∫ φ, ‖U φ i j‖ ^ 2 ∂μ else 0) := by
  have hn (i j : TorusSite L) :
      0 ≤ (if d < torusDist i j then ∫ φ, ‖U φ i j‖ ^ 2 ∂μ else 0) := by
    split_ifs
    · exact integral_nonneg fun _ => sq_nonneg _
    · exact le_rfl
  unfold farNormSq
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hn i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j)]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · exact locality_norm_sq _ (hU i j)
  · exact ENNReal.ofReal_zero.symm

/-- Increasing the distance can only remove summands of the tail norm. -/
public theorem locality_far_antitone {μ : Measure (TorusField L)}
    (U : TorusField L → TorusSite L → TorusSite L → ℂ) : Antitone (farNormSq μ U) := by
  intro d e hde
  unfold farNormSq
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (hde.trans_lt h)).elim
  · exact zero_le
  · exact le_rfl

end Phi44.Proofs
