module

public import Phi44.Statements.P1.GaussianCouplingBound
public import Phi44.Statements.S1011.OneLink
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
import Phi44.Proofs.P1.Couple.TunedWave
import Phi44.Proofs.P1.Couple.TunedLimit
import Phi44.Proofs.P1.Couple.SpectralData
import Phi44.Proofs.P1.Couple.ReplaceCovariance
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! Theorem C, paper lines 173–180 and 3278–3361. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem eventually_setup_and {P Q : TunedSetup → Prop}
    (hP : TunedSetup.Eventually P) (hQ : TunedSetup.Eventually Q) :
    TunedSetup.Eventually (fun D => P D ∧ Q D) := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hP, hQ] with κ hP hQ
  filter_upwards [hP, hQ] with b hP hQ
  intro hb ho
  filter_upwards [hP hb ho, hQ hb ho] with θ hP hQ
  intro Q₀ hQ₀ hRatio
  filter_upwards [hP Q₀ hQ₀ hRatio, hQ Q₀ hQ₀ hRatio] with Cbar hP hQ
  exact hP.and hQ

private theorem eventually_setup_exists {P : TunedSetup → Prop} (h : TunedSetup.Eventually P) :
    ∃ D : TunedSetup, P D := by
  unfold TunedSetup.Eventually at h
  obtain ⟨κ, hκ⟩ := h.exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hκ
  let b := 2 * b₀ + 3
  have hb : b₀ ≤ b := by dsimp [b]; omega
  have hpos : 0 < b := by dsimp [b]; omega
  have hodd : Odd b := ⟨b₀ + 1, by dsimp [b]; omega⟩
  have hθ := (hb₀ b hb) hpos hodd
  obtain ⟨θ, hθ, hθ₀⟩ := (hθ.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨q, hq⟩ := exists_nat_ge ((b : ℝ) ^ 2 / θ)
  let Q := 2 * (q + 1)
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQq : (q : ℝ) ≤ Q := by exact_mod_cast (show q ≤ Q by dsimp [Q]; omega)
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hratio : IsDepthRatio b θ Q :=
    ⟨hθ₀.1, hQ, ⟨q + 1, by dsimp [Q]; omega⟩, hq.trans (hQq.trans (by nlinarith))⟩
  obtain ⟨Cbar, hCbar⟩ := (hθ Q hQ hratio).exists
  obtain ⟨K', hK'⟩ := hCbar.exists
  exact ⟨⟨κ, b, θ, Q, Cbar, K', hpos, hQ⟩, hK'⟩

/-- Translation-invariant simultaneous coupling with the covariance-matched
and free Gaussian fields. -/
public theorem gaussianCouplingBound_of (h1 : Phi44.OneLink.Stmt) (h2 : Phi44.LevelLawChain.Stmt)
    (h3 : Phi44.FlowExports.Stmt) (h4 : Phi44.TunedMass.Stmt) (h5 : Phi44.BoundsAtEveryField.Stmt)
    (h6 : Phi44.GaussianReference.Stmt) (h7 : Phi44.InfraredBound.Stmt)
    (h8 : Phi44.BlockAverage.adjointPlaneWave.Stmt) (_h9 : Phi44.RiemannSum.Stmt)
    (h10 : Phi44.CriticalPoint.Stmt) (h11 : Phi44.TunedTori.Stmt)
    (h12 : Phi44.CriticalCovariance.Stmt) (h13 : Phi44.CriticalFlow.Stmt)
    (h14 : Phi44.FlowStiffnessEq.Stmt) (h15 : Phi44.TunedFlowExists.Stmt) :
    Phi44.GaussianCouplingBound.Stmt := by
  have hw := coupling_tuned_torus_wave h1 h2 h4 h3 h5 h6
    (gaussianReferencePlaneWave_of torusFourier h8) gaussianReferenceAlias h7
  obtain ⟨D, ⟨hb, hQ, U, hU, hWave⟩, hTori, hExists⟩ :=
    eventually_setup_exists (eventually_setup_and hw (eventually_setup_and h11 h15))
  obtain ⟨c, hc, A, hA, hSpec⟩ := coupling_critical_spectral_data h10 h12 h13 h14 h15
  let B := U * (1 + Real.log (1 + (D.Q : ℝ))) ^ 2 * (2 * Real.pi)⁻¹ ^ 4
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C := 2 * (B + A * (2 * Real.pi)⁻¹ ^ 4)
  have hC : 0 < C := by dsimp only [C]; positivity
  have eventual := hWave.and (hTori.and (hExists.and
    (hSpec.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))))
  obtain ⟨g₀, hg₀, hAll⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp eventual
  refine ⟨g₀, hg₀, C, hC, fun g hg hg₀' => ?_⟩
  obtain ⟨hW, hT, ⟨T⟩, ⟨hD8, hProb, hShift, G, hG, hIR, hGap⟩, hg₁⟩ := hAll (x := g) ⟨hg, hg₀'⟩
  obtain ⟨hCov, P, hP, hPs, hPμ, hPG, hPc⟩ :=
    coupling_tuned_periodic_limit hb hQ hg hg₁.2 hU.le T hShift (TunedTori.Stmt.tunedFlow hT T).2
      hD8.integrableOn_inv_latticeSymbol (hW T)
  exact ⟨hD8, coupling_replace_critical_covariance P hPs hg hD8.stiffness_pos hc hA.le hB hG
    hD8.integrableOn_inv_latticeSymbol hIR hGap hPμ hPG hCov hPc⟩

end Phi44.Proofs
