module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.Foundations.Fnd.Ineq.Boxes
import Phi44.Proofs.Foundations.Fnd.Ineq.Blocks
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Phi44.Proofs.Foundations.Fnd.SobHardy.Continuum
import Phi44.Proofs.Foundations.Fnd.SobHardy.Lattice
import Phi44.Proofs.Foundations.Fnd.SobHardy.Torus
import Phi44.Proofs.Foundations.Fnd.Walk.Gaussian
import Phi44.Proofs.Foundations.Fnd.Walk.Torus
import Phi44.Proofs.S7.Ref
import Phi44.Proofs.S7.RefAlias
import Phi44.Proofs.S7.RefIneq
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.S7.Ref.RealSymbol

/-! # Gaussian reference inputs for the differentiated step -/

namespace Phi44.Proofs

/-- Instantiation of Proposition 7.1 from the proved Fourier, contour,
random-walk and Poincaré inputs. -/
public theorem zstep_reference_data : GaussianReference.Stmt := by
  have hp := gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave
  exact gaussianReference_of hp
    (gaussianReferenceAlias_of torusFourier torusPoissonSummation contourShiftPeriodic hp)
    (gaussianReferenceInequalities_of neumannPoincareBox blockPoincare conjugationIdentity
      hardyR4 latticeSobolevHardy torusSobolevHardy)
    torusFourier torusPoissonSummation contourShiftPeriodic
    randomWalkKernelGaussianBound randomWalkKernelTorus

/-- The constant mode bounds the mass-kernel total away from zero throughout
the fitted stiffness range (paper lines 1736–1738). -/
public theorem zstep_reference_totals (h : ReferenceTotals.partRef.Stmt) :
    ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ m : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
        let d := (1 + t * tau b m)⁻¹
        1 / 9 ≤ d ^ 2 ∧ 0 < d ^ 4 ∧
        ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
          matrixTotal (refInvDerivT b m N ν t) = d ^ 2 ∧
          matrixTotal (refCov b m N ν t)⁻¹ = t * d ∧
          tensorTotal (quarticProfile b m N ν t) = d ^ 4 := by
  obtain ⟨_, _, _, _, h⟩ := h
  intro b N _ _ hb ho he m t ht hs d
  obtain ⟨hτ₀, hτ₂⟩ := tau_mem_Icc hb m
  have hp : 0 < 1 + t * tau b m := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.1.le hτ₀)
  have hu : 1 + t * tau b m ≤ 3 := by
    have hh := mul_le_mul ht.2 hτ₂ hτ₀ (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hlow : (3 : ℝ)⁻¹ ≤ d := inv_anti₀ hp hu
  refine ⟨by nlinarith only [hlow, sq_nonneg (d - 1 / 3)], pow_pos (inv_pos.mpr hp) _, ?_⟩
  intro ν hν
  have hh := h b hb ho N he m ν hν t ht hs
  exact ⟨hh.2.2.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.1⟩

end Phi44.Proofs
