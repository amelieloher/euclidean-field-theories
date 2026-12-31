module

public import Phi44.Statements.S1314.Ratio
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.P1b.MobilityLimit
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.Foundations.P1b.Gradient
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S12.SourceResolvent
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ResponseUpToWavelength
import Phi44.Proofs.S1314.Ratio.Stiffness
import Phi44.Proofs.S1314.Ratio.CriticalResponse
import Phi44.Proofs.S1314.Ratio.MobilitySum
import Phi44.Proofs.S1314.Ratio.ResponseScale
import Phi44.Proofs.S1314.Ratio.Scales
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Theorem 14.1, stiffness and mobility at a finite length

The two-momentum cancellation gives (e.ratio2nu), lines 5101–5121.
The zero-wave response asymptotic and summation of its derivative
contribution give (e.ratio2eta), lines 5328–5359.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

open Ratio MobilityAux

private theorem raw_square_error {W s L I δ τ : ℝ} (hW : 0 ≤ W) (hs : 0 < s) (hLI : 0 ≤ L * I)
    (hτ : τ ≤ 1) (hτδ : τ * (2 * Real.sqrt (L * I) + 1) ≤ δ)
    (h : |Real.sqrt W / s - Real.sqrt (L * I)| ≤ τ) :
    |W - L * I * s ^ 2| ≤ δ * s ^ 2 := by
  have he := square_gap (by positivity : 0 ≤ Real.sqrt W / s)
    (Real.sqrt_nonneg (L * I)) hτ h
  have hdiv : W / s ^ 2 - L * I = (W - L * I * s ^ 2) / s ^ 2 := by
    field_simp
  rw [div_pow, Real.sq_sqrt hW, Real.sq_sqrt hLI, hdiv, abs_div, abs_of_pos (sq_pos_of_pos hs)] at he
  exact (div_le_iff₀ (sq_pos_of_pos hs)).mp (he.trans hτδ)

private theorem symbol_mobility_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → Ω → Field} (hzero : symbolAtInfinity φ P 0 = 0) {R : ℝ}
    (hreal : (dynSymbol φ P R 0).im = 0) :
    ((alphaSymbol φ P R 0 : ℝ) : ℂ) = (R : ℂ) ^ 2 * dynSymbol φ P R 0 := by
  have hcast : ((dynSymbol φ P R 0).re : ℂ) = dynSymbol φ P R 0 := by
    apply Complex.ext <;> simp [hreal]
  rw [alphaSymbol, hzero, sub_zero, Complex.ofReal_mul, Complex.ofReal_pow, hcast]

/-- Theorem 14.1 (t.ratio2), paper lines 5066–5078. -/
public theorem finiteLengthRatio_of (h1 : Phi44.Analyticity.Stmt)
    (h2 : Phi44.InfiniteVolume.partLimits.Stmt) (h3 : Phi44.InfiniteVolume.partBounds.Stmt)
    (h4 : Phi44.SmallMomenta.Stmt) (h5 : Phi44.CriticalCovariance.Stmt)
    (h6 : Phi44.CriticalPoint.Stmt) (h7 : Phi44.CriticalFlow.Stmt) (h8 : Phi44.TunedMass.Stmt)
    (h9 : Phi44.FlowStiffnessEq.Stmt) (h10 : Phi44.CriticalSymbolExpansion.Stmt)
    (h11 : Phi44.TwoGradients.Stmt) (h12 : Phi44.CubicIntegral.Stmt)
    (h13 : Phi44.Mobility.partBound.Stmt) (h14 : Phi44.TestedEquation.Stmt)
    (h15 : Phi44.AveragedGradients.Stmt) (_h16 : Phi44.SourceResolvent.Stmt)
    (h17 : Phi44.FlowExports.Stmt) (h18 : Phi44.TransferOfGradients.Stmt)
    (h19 : Phi44.ResponseIdentities.Stmt) (h20 : Phi44.ResponseUpToWavelength.Stmt)
    (h21 : Phi44.ResponseFamily.ExistsUnique.Stmt) (h22 : Phi44.FormResolvent.ExistsUnique.Stmt)
    (h23 : Phi44.MobilityEqLimit.Stmt) (h24 : Phi44.TransferMatrix.ExistsUnique.Stmt)
    (h25 : Phi44.SpinPotential.Regular.Stmt) (h26 : Phi44.ChainConsistency.Stmt)
    (h27 : Phi44.ChainDomination.Stmt) : Phi44.FiniteLengthRatio.Stmt := by
  have hStiff := stiffness_bands h1 h2 h3 h4 h5 h6 h7 h9 h10
  have hW := critical_response_bands h2 h3 h7 h8 h11 h12 h13 h14 h15 h17 h18 h19 h20
    h21 h22 h24 h25 h26 h27
  obtain ⟨g₀, hg₀, hMobEq⟩ := h23
  refine tunedEventually_mono ?_ (tunedEventually_and hStiff
    (tunedEventually_and hW (tunedEventually_and h2 (tunedEventually_and h3
      (tunedEventually_and h7 (tunedEventually_and h13 tunedEventually_three_le_b))))))
  rintro D ⟨hStiff, hW, hLim, ⟨C, hC, hBounds⟩, ⟨c, hc, Cf, hCf, hFlow⟩, ⟨_, _, hMob⟩, hb₃⟩
  have hb : 1 < D.b := by omega
  have hb₀ : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  filter_upwards [hStiff, hW, hLim, hBounds, hFlow, hMob, Ioo_mem_nhdsGT hg₀] with
    g hStiff hW hLim hBounds hFlow hMob hg
  obtain ⟨hObjects, hη, hMobEq⟩ := hMobEq g hg
  refine ⟨hObjects, hη, fun T Ω _ P _ ξ φ hφ => ?_⟩
  obtain ⟨hSymbol, hEtaLim⟩ := hMobEq Ω P ξ φ hφ
  refine ⟨hSymbol, fun ε hε => ?_⟩
  let η := criticalMobility g
  let a := T.critG
  let L := dynInverseMobility φ P
  let α (R : ℝ) := alphaSymbol φ P R 0
  let W (R : ℝ) := responseSqNormZ4 φ P R 0
  obtain ⟨_, hpR, _, _, _, _, hZero⟩ := hLim T Ω P ξ φ hφ
  obtain ⟨hαmono, hαlim, _⟩ := hMob T Ω P ξ φ hφ
  have hCast (R : ℝ) (hR : 0 < R) : (α R : ℂ) = (R : ℂ) ^ 2 * dynSymbol φ P R 0 :=
    symbol_mobility_eq hZero (hpR 0 R hR).2.2.2.1
  have hηlim : Tendsto α atTop (𝓝 η⁻¹) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hEtaLim
    rw [← Complex.ofReal_inv, Complex.ofReal_re] at hh
    change Tendsto (fun R : ℝ => ((R : ℂ) ^ 2 * dynSymbol φ P R 0).re) atTop (𝓝 (η⁻¹ : ℝ)) at hh
    refine hh.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
    rw [← hCast R hR, Complex.ofReal_re]
  have hLeq : L = η⁻¹ := tendsto_nhds_unique hαlim hηlim
  have hLI : 0 ≤ η⁻¹ * cubicIntegral := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    unfold cubicIntegral
    exact mul_nonneg (inv_nonneg.mpr hη.le) (by positivity)
  obtain ⟨_, _, hSize, _, _, hSum, hTail, _⟩ := hFlow.2 T
  obtain ⟨ha, haComp⟩ := positive_compare hg.1 hc hCf.le
    (fun n => ⟨(hSize n).1, (hSize n).2.1⟩)
  have haLim := critical_coupling_tendsto_zero (g := g) ha (fun n => (hSize n).2.1)
  have hBand : ∀ δ > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ r ∈ Icc ((D.b : ℝ) ^ n) ((D.b : ℝ) ^ (n + 1)),
      |W r - (η⁻¹ * cubicIntegral) * (a n * r) ^ 2| ≤ δ * (a n * r) ^ 2 := by
    intro δ hδ
    let B := 2 * Real.sqrt (η⁻¹ * cubicIntegral) + 1
    have hB : 0 < B := by dsimp [B]; positivity
    let τ := min 1 (δ / B)
    have hτ : 0 < τ := lt_min zero_lt_one (div_pos hδ hB)
    obtain ⟨m₀, hm₀⟩ := hW T Ω P ξ φ hφ τ hτ
    refine ⟨m₀, fun n hn r hr => ?_⟩
    obtain ⟨hn₀, h⟩ := hm₀ n hn r hr
    change 0 ≤ W r at hn₀
    change |Real.sqrt (W r) / (a n * r) - Real.sqrt (L * cubicIntegral)| ≤ τ at h
    rw [hLeq] at h
    have ht : τ * B ≤ δ := (le_div_iff₀ hB).mp (min_le_right _ _)
    exact raw_square_error hn₀ (mul_pos (ha n) ((pow_pos hb₀ n).trans_le hr.1)) hLI
      (min_le_left _ _) ht h
  have hDeficit := mobility_deficit_of_response (a := α) (W := W) hb hη hCf.le ha haLim
    (fun m i => haComp m (m + i) (Nat.le_add_right ..)) hSum hTail hαmono hηlim
    (fun r hr => (hpR 0 r hr).2.2.2.2.2.2) (fun _ => rfl)
    (fun n r hr => ((hBounds T Ω P ξ φ hφ 0 zero_in_brillouin).2.1 n r hr).1) hBand
  obtain ⟨mη, hmη⟩ := hDeficit ε hε
  obtain ⟨mν, hmν⟩ := hStiff T Ω P ξ φ hφ ε hε
  refine ⟨max mη mν, fun m hm R hR => ⟨hmν m ((le_max_right ..).trans hm) R hR, ?_⟩⟩
  have hR₀ : 0 < R := (pow_pos hb₀ m).trans_le hR.1
  rw [div_eq_mul_inv, dynMobilityAt, inv_inv, ← hCast R hR₀,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact hmη m ((le_max_left ..).trans hm) R hR

end Phi44.Proofs
