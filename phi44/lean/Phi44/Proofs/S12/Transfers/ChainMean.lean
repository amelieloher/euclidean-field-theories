module

public import Phi44.Proofs.S12.Transfers.MixtureMean
public import Phi44.Proofs.S12.Transfers.Moments
public import Phi44.Proofs.S12.Transfers.Posterior
import Phi44.Proofs.S8b.Exports.PredictionChainPairing
import Phi44.Proofs.S8b.Exports.PredictionStepPairing
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# Tweedie's identity for the observation chain

The score formula in line 4054 is applied to the actual forward and
backward kernels of the tuned torus.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix ComplexConjugate

namespace Phi44.Proofs.Transfers

/-- The conditional Gaussian center, in the coordinates of the terminal field. -/
public theorem chain_center
    (hFlow : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (hLift : LiftLaw.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (h : e + (d + 1) ≤ M + 1) :
    let Ch := depthChain b Q M mass g
    ∀ (S : Matrix (TorusSite (Ch.extSide (e + (d + 1))))
        (TorusSite (Ch.extSide (e + (d + 1)))) ℝ), S.PosDef →
      (∀ φ, Ch.forwardLaw e (d + 1) h φ = (multivariateGaussian 0 S).map
        (fun ξ => Ch.meanMap e (d + 1) h *ᵥ φ + WithLp.ofLp ξ)) →
      Differentiable ℝ (Ch.H (e + d)) →
      ∀ i, Continuous (Ch.condExpUp e (d + 1) h (fun x => ((Ch.meanMap e (d + 1) h *ᵥ x) i : ℝ))) →
        ∀ z, Ch.condExpUp e (d + 1) h (fun x => ((Ch.meanMap e (d + 1) h *ᵥ x) i : ℝ)) z =
          ((z i - (S *ᵥ fun j => partialAt (Ch.H (e + d)) j z) i : ℝ) : ℂ) := by
  intro Ch S hS hS' hH i hU
  let A (x : TorusField (Ch.extSide e)) := Ch.meanMap e (d + 1) h *ᵥ x
  let H : TorusField (Ch.extSide (e + (d + 1))) → ℝ := Ch.H (e + d)
  let μ := Ch.extLaw e
  let ν := Ch.extLaw (e + (d + 1))
  let P := Ch.forwardLaw e (d + 1) h
  have hν : ν = gibbsLaw H := rfl
  have hG : HasGibbsDensity H := (hFlow b Q M mass g hg).2.2.1 (e + d) (by omega)
  let : IsProbabilityMeasure μ := exports_level_probability hFlow b Q M mass g hg e (by omega)
  let : IsProbabilityMeasure ν := hν.symm ▸ hG.isProbabilityMeasure
  have hA : Measurable A := (Ch.meanMap e (d + 1) h).mulVecLin.toContinuousLinearMap.continuous.measurable
  have hX : MemLp (fun x => A x i) 2 μ :=
    memLp_finsetSum _ fun j _ =>
      (coordinate_memLp hFlow hCons hLift b Q M mass g hg e (by omega) j).const_mul _
  have hK (k : ℕ) (hk : k ≤ Ch.M) : Measurable (Ch.stepLaw k hk) :=
    (TwoGrad.backward_step_marginal hCons b Q M mass g hg k hk).1
  have hD (r n : ℕ) (hn : r + (n + 1) ≤ Ch.M + 1) z :
      IsProbabilityMeasure (Ch.stepLawUp r (n + 1) hn z) ∧
        ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧ Ch.stepLawUp r (n + 1) hn z ≤ K • Ch.extLaw r :=
    hDom b Q M mass g hg r n hn z
  have hone (z : TorusField (Ch.extSide (e + (d + 1)))) :
      Ch.condExpUp e (d + 1) h (fun _ => 1) z = 1 := by
    let : IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h z) := (hD e d h z).1
    rw [condExp_eq_posterior Ch hK hD e (d + 1) h (memLp_const (1 : ℂ)) z, integral_const, probReal_univ, one_smul]
  refine gibbs_tweedie μ S hS A hA H hH hG P hS' ?_ i (hX.integrable (by norm_num))
    (Ch.condExpUp e (d + 1) h (fun x => (A x i : ℂ))) hU ?_
  · intro ψ hψ hψc
    have hψL : MemLp (fun z => (ψ z : ℂ)) 2 ν :=
      compact_memLp (μ := ν) (ψ := ψ) hψ.continuous hψc
    have hh := exports_chain_pairing hFlow hCons b Q M mass g hg e (d + 1) h
      (fun _ => 1) (fun z => (ψ z : ℂ)) (memLp_const (1 : ℂ)) hψL
    change (∫ x, conj (1 : ℂ) * (∫ y, (ψ y : ℂ) ∂P x) ∂μ) =
      ∫ y, conj (Ch.condExpUp e (d + 1) h (fun _ => 1) y) * (ψ y : ℂ) ∂ν at hh
    simp only [hone, map_one, one_mul] at hh
    exact hh
  · intro ψ hψ hψc
    have hψL : MemLp (fun z => (ψ z : ℂ)) 2 ν :=
      compact_memLp (μ := ν) (ψ := ψ) hψ.continuous hψc
    have hh := exports_chain_pairing hFlow hCons b Q M mass g hg e (d + 1) h
      (fun x => (A x i : ℂ)) (fun z => (ψ z : ℂ)) hX.ofReal hψL
    have hh' := congrArg (fun z : ℂ => conj z) hh
    change conj (∫ x, conj (A x i : ℂ) * (∫ y, (ψ y : ℂ) ∂P x) ∂μ) =
      conj (∫ y, conj (Ch.condExpUp e (d + 1) h (fun x => (A x i : ℂ)) y) * (ψ y : ℂ) ∂ν) at hh'
    change (∫ x, (A x i : ℂ) * (∫ y, (ψ y : ℂ) ∂P x) ∂μ) =
      ∫ y, Ch.condExpUp e (d + 1) h (fun x => (A x i : ℂ)) y * (ψ y : ℂ) ∂ν
    calc
      _ = conj (∫ x, conj (A x i : ℂ) * (∫ y, (ψ y : ℂ) ∂P x) ∂μ) := by
        rw [← integral_conj]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [map_mul, Complex.conj_conj, ← integral_conj]
          simp only [Complex.conj_ofReal]
      _ = _ := hh'.trans (by
        rw [← integral_conj]
        apply integral_congr_ae
        exact ae_of_all _ fun _ => by simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal])

end Phi44.Proofs.Transfers
