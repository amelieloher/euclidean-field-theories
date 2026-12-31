module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.Foundations.Green.Subordination
import Phi44Eps.Proofs.Foundations.Kernels.Heat

/-!
# Strict positivity of the lattice Green function

This follows from subordination (paper, line 3864) and strict positivity of the
lattice heat kernel at every positive time.
-/

open MeasureTheory Set

namespace Phi44Eps.Proofs

public theorem greenKernelPositive : GreenKernelPositive.Stmt := by
  intro ε hε hε1 x
  obtain ⟨hint, hgreen⟩ := greenSubordination ε hε hε1 x
  have hα : 0 < alphaExp ε / 2 := by unfold alphaExp; linarith
  have hpos (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      0 < t ^ (alphaExp ε / 2 - 1) * heatKernel t x :=
    mul_pos (Real.rpow_pos_of_pos ht _) ((heatKernelBasic.1 t ht.le).2.2.2 ht x)
  rw [hgreen]
  refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hα)) ?_
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => t ^ (alphaExp ε / 2 - 1) * heatKernel t x) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hpos t ht).le
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hint).2
  have hs : Ioi (0 : ℝ) ⊆ Function.support
      (fun t => t ^ (alphaExp ε / 2 - 1) * heatKernel t x) :=
    fun t ht => (hpos t ht).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

end Phi44Eps.Proofs
