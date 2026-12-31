module

public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.TestedGradient
import Phi44.Proofs.S1314.TwoGrad.StationaryClip
import Phi44.Proofs.S1314.TwoGrad.RealTest
import Phi44.Proofs.S1314.TwoGrad.LinkFamily
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The prepared test at a tuned level

For the real sector-zero datum, Lemma 12.8 and the Bochner
identity bound the weak Hessian. Smooth approximation and
clipping preserve a uniform Hessian bound and localize the
change of the pairing to explicit events.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.TwoGrad

/-- The properties of the clipped test used in Steps 2–6. -/
public structure ClippedLevelTest (L : ℕ) [NeZero L] (μ : Measure (TorusField L))
    (v : TorusField L → TorusSite L → ℂ) (σ gm K B ε : ℝ) where
  smooth : TorusField L → TorusSite L → ℂ
  clipped : TorusField L → TorusSite L → ℂ
  event : TorusSite L → Set (TorusField L)
  event_measurable : ∀ i, MeasurableSet (event i)
  smooth_memLp : ∀ i, MemLp (fun φ => smooth φ i) 2 μ
  clipped_contDiff : ∀ i, ContDiff ℝ ∞ (fun φ => clipped φ i)
  clipped_weak : ∀ i, IsWeakGrad μ (fun φ => clipped φ i) (classicalGrad fun φ => clipped φ i)
  clipped_pointwise : ∀ φ i, (clipped φ i).im = 0 ∧ ‖clipped φ i‖ ≤ 2 * gm⁻¹ ^ 6 / (L : ℝ)^2
  agrees : ∀ i φ, φ ∉ event i → smooth φ i = clipped φ i
  clip_difference : ∀ i φ, ‖smooth φ i - clipped φ i‖ ≤ ‖smooth φ i‖
  event_prob : ∀ i, μ (event i) ≤ ENNReal.ofReal (4 * K^2 * gm^12 / σ)
  approx : (sqNormField μ (smooth - v)).toReal ≤ ε ^ 2
  smooth_norm : σ * (sqNormField μ smooth).toReal ≤ 4 * K ^ 2
  clipped_norm : σ * (sqNormField μ clipped).toReal ≤ 4 * K ^ 2
  clipped_grad : (∑ i, (sqNormField μ (classicalGrad (fun φ => clipped φ i))).toReal) ≤ B

private theorem tested_hessian_as_field_sum {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (v : TorusField L → TorusSite L → ℂ) (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (hU : ∀ i, IsWeakGrad μ (fun φ => v φ i) (fun φ x => U φ i x)) :
    (∑ i, (sqNormField μ (fun φ x => U φ i x)).toReal) =
      (∑ x, ∑ y, ∫⁻ φ, ‖U φ x y‖ₑ ^ 2 ∂μ).toReal := by
  have he (i : TorusSite L) :
      sqNormField μ (fun φ x => U φ i x) = ∑ y, ∫⁻ φ, ‖U φ i y‖ₑ ^ 2 ∂μ := by
    unfold sqNormField
    exact lintegral_finsetSum' _ fun y _ => ((hU i).2.1 y).aestronglyMeasurable.aemeasurable.enorm.pow_const _
  rw [← ENNReal.toReal_sum]
  · simp only [he]
  · intro i _
    exact sqNormField_ne_top (hU i).2.1

/-- The form-resolvent test has the generator bounds for Step 1
and the smooth clipped approximation for Step 2. -/
public theorem prepare_level_test (hTest : TestedEquation.Stmt) (hBochner : BochnerIdentity.Stmt)
    (hTune : TunedMass.Stmt) (hBounds : BoundsAtEveryField.Stmt)
    (hMatrix : TransferMatrix.ExistsUnique.Stmt) (hSpin : SpinPotential.Regular.Stmt)
    (hD : FlowDomain.Stmt) (hRes : FormResolvent.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∃ K > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ j ≤ M,
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      ∀ α R : ℝ, 1 ≤ α → 0 < R →
        let σ := D.ell j ^ 2 / R ^ 2
        let μ := T.law M j
        T.coup M j ≤ σ →
      ∀ (z f : TorusField (D.levSide M j) → ℂ)
        (v : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
        (∀ φ, (z φ).im = 0) → z ∈ sectorPerp μ 0 → sqNorm μ z ≤ 1 →
        IsFormResolvent μ (sectorPerp μ 0) (α * σ) z f v →
      ∀ (gm ε : ℝ), 0 < gm → 0 < ε →
        (∃ h, IsWeakGenerator μ f v h ∧ Real.sqrt (sqNorm μ h).toReal ≤ K) ∧
        Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal ≤ K ∧
        Nonempty (ClippedLevelTest (D.levSide M j) μ v σ gm K B ε) := by
  obtain ⟨C,hC,hClip⟩ := stationary_clipped_test
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    (tested_hessian_bound hTest hBochner hTune hBounds hMatrix hSpin)
    (tuned_link_hessian hTune hBounds hMatrix hSpin))
  intro D hD'
  obtain ⟨⟨K,hK,B,hB,hTests⟩, _,_,_,_,hReg⟩ := hD'
  refine ⟨K,hK,1 + C ^ 2 * (2 * B + 2),by positivity,?_⟩
  filter_upwards [hTests,hReg] with g hTests hReg
  intro hg T M hM j hj A Z G hF α R hα hR σ μ hgj z f v hzR hz hzN hf gm ε hgm hε
  obtain ⟨h,U,hgen,hU,hv,hh,hUN⟩ := hTests T M hM j hj A Z G hF α R (by linarith) hR hgj z f v hz hzN hf
  let H := flowEnergy D.b D.Q M (T.lam M) g j
  have hH : IsRegularEnergy H := ((hReg T M hM).2 j hj).1
  have hCts : Continuous H := hH.1.continuous
  have hDen : HasGibbsDensity H := (hD D.b D.Q M (T.lam M) g hg).2.2.1 j hj
  have hℓ : 0 < D.ell j := pow_pos (by exact_mod_cast D.b_pos) _
  have hs : 0 < σ := div_pos (pow_pos hℓ _) (pow_pos hR _)
  have hrate : 0 < α * σ := mul_pos (zero_lt_one.trans_le hα) hs
  have hReal := (form_resolvent_real hRes hCts hDen hrate hzR hf).2
  have hUr (i x) : ∀ᵐ φ ∂μ, (U φ i x).im = 0 := weakGrad_real hCts hDen (hU i) (hReal i) x
  have hBnd : (∑ i, (sqNormField μ (fun φ x => U φ i x)).toReal) ≤ B :=
    (tested_hessian_as_field_sum v U hU).le.trans hUN
  obtain ⟨q,w,E,hE,hq,hwD,hw,hwr,hqw,hqr,hProb,hApprox,hqN,hwN,hDN⟩ :=
    hClip hCts hH.2.2.1 hDen hf.2.1.2.2.1 hf.2.2.1 U hU hReal hUr hs hgm hK hε hv hBnd
  exact ⟨⟨h,hgen,hh⟩, hv, ⟨⟨q,w,E,hE,hq,hwD,hw,hwr,hqw,hqr,hProb,hApprox,hqN,hwN,
    hDN.trans (le_add_of_nonneg_left zero_le_one)⟩⟩⟩

end Phi44.Proofs.TwoGrad
