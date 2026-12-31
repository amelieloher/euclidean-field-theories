module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Proofs.S1314.TwoGrad.TestPreparation
public import Phi44.Proofs.S1314.TwoGrad.ProfileInsertion
import Phi44.Proofs.S1314.TwoGrad.LagRatios
import Phi44.Proofs.S1314.TwoGrad.CorrectorColumns
import Phi44.Proofs.S1314.TwoGrad.CorrectorMean
import Phi44.Proofs.S1314.TwoGrad.CorrectorMoment
import Phi44.Proofs.S1314.TwoGrad.FinalPairing
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.VolumeErrors
import Phi44.Proofs.S1314.TwoGrad.TaperConstruction
import Phi44.Proofs.S1314.TwoGrad.ClippedLift
import Phi44.Proofs.S1314.TwoGrad.ClippedCancellation
import Phi44.Proofs.S1314.TwoGrad.TaperedAverage
import Phi44.Proofs.S1314.TwoGrad.ProfileErrors
import Phi44.Proofs.S1314.TwoGrad.TerminalRates
import Phi44.Proofs.S1314.TwoGrad.ScaledPairing
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy

/-! # The spin corrector and the final clipped pairing -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

open TwoGrad

/-- The differentiable lifted amplitudes, with their norm and gradient estimates. -/
public abbrev ClippedLiftEstimate (D : TunedSetup) (K₀ : ℝ) : Prop :=
  ∀ (Q M : ℕ) [inst : NeZero Q] (mass g : ℝ),
    0 < g →
      ∀ (j : ℕ) (hj : j ≤ M),
        let C := depthChain D.b Q M mass g;
        have μ := C.extLaw 0;
        have ν := C.extLaw (j + 1);
        ∀ (v : TorusField (C.side j) → TorusSite (C.side j) → ℂ),
          (∀ (y : TorusSite (C.side j)), MemLp (fun (φ : TorusField (C.side j)) => v φ y) 2 ν) →
            (∀ (y : TorusSite (C.side j)), Measurable fun (φ : TorusField (C.side j)) => v φ y) →
              (∀ (φ : TorusField (C.side j)) (y : TorusSite (C.side j)), (v φ y).im = 0) →
                ∀ (a : ℝ),
                  0 ≤ a →
                    (∀ (φ : TorusField (C.side j)) (y : TorusSite (C.side j)), ‖v φ y‖ ≤ a) →
                      let h : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j+1) ≤ M+1; omega
                      
                      have Θ := fun (φ : TorusField (C.side 0)) (y : TorusSite (C.side j)) =>
                        C.condExpDown 0 (j + 1) h
                          (fun (ψ : TorusField (C.extSide (0 + (j + 1)))) => v (castField (C.extSide_spins j) ψ) y) φ;
                      have θ := fun (y : TorusSite (C.side j)) (φ : TorusField (C.side 0)) => (Θ φ y).re;
                      have A := (1 + √K₀) * a;
                      (∀ (y : TorusSite (C.side j)), Differentiable ℝ (θ y)) ∧
                        (∀ (y : TorusSite (C.side j)) (φ : TorusField (C.side 0)), |θ y φ| ≤ A) ∧
                          (∀ (y : TorusSite (C.side j)) (φ : TorusSite (C.side 0) → ℝ),
                              ∑ x : TorusSite (C.side 0), partialAt (θ y) x φ ^ 2 ≤ (A / ↑D.b ^ j) ^ 2) ∧
                            (∀ (φ : TorusField (C.side 0)) (y : TorusSite (C.side j)), ↑(θ y φ) = Θ φ y) ∧
                              (∀ (y : TorusSite (C.side j)), MemLp (fun (φ : TorusField (C.side 0)) => Θ φ y) 2 μ) ∧
                                (sqNormField μ Θ).toReal ≤ (sqNormField ν v).toReal

/-- The monotone response coefficients and the sum of their band increments. -/
public abbrev ResponseBandTelescope (D : TunedSetup) (g C₄ : ℝ) : Prop :=
  ∀ (T : TunedFlow D g) (M : ℕ),
    1 ≤ M →
      ∀ (n d : ℕ),
        n + d ≤ M →
          ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
            IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
              have α := fun (r : ℝ) => responseCoeff (T.gibbs M) (wave 0) (Z r);
              1 ≤ α (D.ell n) ∧
                α (D.ell n) ≤ α (D.ell (n + d)) ∧
                  ∀ (K : ℝ), (∀ l < d, |T.coup M (n + l)| ≤ K) → α (D.ell (n + d)) - α (D.ell n) ≤ C₄ * ↑d * K ^ 2

/-- The squared norm of the shorter column after centering and conditioning. -/
public abbrev CenteredCorrectorEstimate (D : TunedSetup) (g C₅ : ℝ) : Prop :=
  0 < g →
    ∀ (T : TunedFlow D g) (M : ℕ),
      1 ≤ M →
        ∀ (n i : ℕ),
          n ≤ i →
            ∀ (hi : i ≤ M) (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
              (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
              IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
                ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
                  (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
                  IsCorrector (T.gibbs M) (T.lam M) g (D.ell n) N GN →
                    ∀ (x : TorusSite (D.side M)),
                      let Ch := depthChain D.b D.Q M (T.lam M) g;
                      have μ := T.gibbs M;
                      have u := fun (φ : TorusField (D.side M)) => N φ x - ∫ (ψ : TorusField (D.side M)), N ψ x ∂μ;
                      (sqNorm (T.law M i) (Ch.spinsTo i hi u)).toReal ≤
                        (C₅ * T.coup M n * ↑D.b ^ (-(4 * D.kap * (↑i - ↑n)))) ^ 2

/-- The local profile insertion and the summed corrector energy estimate. -/
public abbrev TaperInsertionEstimate (D : TunedSetup) (g C₆ : ℝ) : Prop :=
  0 < g →
    ∀ (T : TunedFlow D g) (M : ℕ),
      1 ≤ M →
        3 ≤ D.side M →
          let L := D.side M;
          have μ := T.gibbs M;
          HasGibbsDensity (gibbsEnergy L (T.lam M) g) →
            ∀ (l n p j : ℕ),
              l ≤ n →
                n ≤ p →
                  p ≤ j →
                    j ≤ M →
                      2 * D.ell n ^ 2 ≤ D.ell p ^ 2 →
                        ∀ (N₁ N₂ N₃ : TorusField L → TorusSite L → ℂ)
                          (U₁ U₂ U₃ : TorusSite L → TorusField L → TorusSite L → ℂ),
                          IsCorrector μ (T.lam M) g (D.ell l) N₁ U₁ →
                            IsCorrector μ (T.lam M) g (D.ell n) N₂ U₂ →
                              IsCorrector μ (T.lam M) g (D.ell p) N₃ U₃ →
                                ∀ (m₁ m₂ m₃ a u : ℝ),
                                  0 ≤ a →
                                    0 < u →
                                      u ≤ 1 →
                                        (∀ (x : TorusSite L), ∫ (φ : TorusField (D.side M)), N₁ φ x ∂μ = ↑m₁) →
                                          (∀ (x : TorusSite L), ∫ (φ : TorusField (D.side M)), N₂ φ x ∂μ = ↑m₂) →
                                            (∀ (x : TorusSite L), ∫ (φ : TorusField (D.side M)), N₃ φ x ∂μ = ↑m₃) →
                                              let w := u ^ 2 * D.ell j;
                                              ∀ (S : TaperData L (TorusSite (D.levSide M j)) (D.ell j) w)
                                                (θ : TorusSite (D.levSide M j) → TorusField L → ℝ),
                                                (∀ (y : TorusSite (D.levSide M j)), Differentiable ℝ (θ y)) →
                                                  (∀ (y : TorusSite (D.levSide M j)) (φ : TorusField L), |θ y φ| ≤ a) →
                                                    (∀ (y : TorusSite (D.levSide M j)) (φ : TorusSite L → ℝ),
                                                        ∑ x : TorusSite L, partialAt (θ y) x φ ^ 2 ≤
                                                          (a / D.ell j) ^ 2) →
                                                      ∀ (F : TorusField L → TorusSite L → ℂ)
                                                        (GF : TorusSite L → TorusField L → TorusSite L → ℂ),
                                                        HVecDomain μ F GF →
                                                          have V := fun (φ : TorusField L) (x : TorusSite L) =>
                                                            ∑ y : TorusSite (D.levSide M j), ↑(θ y φ * S.profile y x);
                                                          have NV := fun (φ : TorusField L) (x : TorusSite L) =>
                                                            N₂ φ x * V φ x;
                                                          have NV' := fun (φ : TorusField L) (x : TorusSite L) =>
                                                            N₁ φ x * V φ x;
                                                          have e := fun (q : ℕ) => 30 * a / u * (D.ell q / D.ell j);
                                                          have d := fun (q : ℕ) =>
                                                            C₆ * a ^ 2 * ↑D.b ^ (-(2 * D.kap * (↑j - ↑q)));
                                                          have card := ↑(Fintype.card (TorusSite (D.levSide M j)));
                                                          ‖l2InnerField μ (V - NV) F‖ ≤
                                                              D.ell n * √(sqNormField μ V).toReal *
                                                                  √(2 * (hForm μ (T.lam M) g F GF F GF).re +
                                                                      24 * w⁻¹ ^ 2 * (sqNormField μ F).toReal) +
                                                                √(card * e n ^ 2) * √(sqNormField μ F).toReal ∧
                                                            ∃ (U :
                                                              TorusSite (D.side M) →
                                                                TorusField (D.side M) → TorusSite (D.side M) → ℂ),
                                                              HVecDomain μ NV U ∧
                                                                D.ell n ^ 2 *
                                                                      (sqNorm μ
                                                                          (spinDivergence (T.lam M) g NV U)).toReal +
                                                                    (sqNormField μ (NV' - NV)).toReal ≤
                                                                  8 * (m₁ - m₃) * (sqNormField μ V).toReal +
                                                                    card *
                                                                      (8 * (a * e l + d l + (a * e p + d p)) +
                                                                        4 * (e l ^ 2 + e n ^ 2))

/-- The residual from conditioning the spin response through a later field. -/
public abbrev SpinRoundTripEstimate (D : TunedSetup) (g C₇ : ℝ) : Prop :=
  0 < g →
    ∀ (T : TunedFlow D g) (M : ℕ),
      1 ≤ M →
        let Ch := depthChain D.b D.Q M (T.lam M) g;
        ∀ (J : Ch.LinkFamily),
          Ch.IsLinkFamily J →
            ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1) (f : TorusField (Ch.extSide e) → ℂ)
              (V : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
              IsWeakGrad (Ch.extLaw e) f V →
                have G := fun (φ : TorusField (Ch.extSide e)) =>
                  Ch.condExpDown e (d + 1) h (Ch.condExpUp e (d + 1) h f) φ;
                (sqNorm (Ch.extLaw e) fun (φ : TorusSite (Ch.extSide e) → ℝ) => f φ - G φ).toReal ≤
                  C₇ * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2 * (sqNormField (Ch.extLaw e) V).toReal

/-- The conditional variance bound for a test with uniformly bounded gradient. -/
public abbrev SpinVarianceEstimate (D : TunedSetup) (g C₈ : ℝ) : Prop :=
  0 < g →
    ∀ (T : TunedFlow D g) (M : ℕ),
      1 ≤ M →
        let Ch := depthChain D.b D.Q M (T.lam M) g;
        ∀ (J : Ch.LinkFamily),
          Ch.IsLinkFamily J →
            ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1) (f : TorusField (Ch.extSide e) → ℂ)
              (V : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
              IsWeakGrad (Ch.extLaw e) f V →
                ∀ (A : ℝ),
                  0 ≤ A →
                    (∀ (φ : TorusField (Ch.extSide e)), ∑ x : TorusSite (Ch.extSide e), ‖V φ x‖ ^ 2 ≤ A) →
                      ∀ᵐ (ψ : TorusField (Ch.extSide (e + (d + 1)))) ∂Ch.extLaw (e + (d + 1)),
                        Ch.condVarUp e (d + 1) h f ψ ≤
                          ENNReal.ofReal (C₈ * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2 * A)

/-- The coefficient of the square-root error in the clipped
pairing. The two energy estimates and the conditional average
enter through their respective squared bounds. -/
@[expose] public noncomputable def clipped_pairing_constant
    (σ₀ K K₀ B₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ Lc U H aInf : ℝ) : ℝ :=
  let VTop := 4 * K ^ 2 / σ₀
  let Amp := 2 * (1 + Real.sqrt K₀)
  let CutTop := 8 * (2*C₄*Lc^2+1) * VTop + 16 * ((30+C₆)*Amp^2) + 8 * (30*Amp)^2
  let AvgTop := 8 * (VTop + (Real.pi^2/4) * B₁) + 4*257*VTop +
    4 * (Amp^2 * (C₅*Lc)^2 + C₈ * Amp^2)
  let SpinTop := Real.sqrt (257*VTop) * U +
    (Real.sqrt VTop * (2 * H + 5 * U) + (30 * Amp) * U) +
    2 * (max C₂ (Real.sqrt C₇) * U) * Real.sqrt CutTop +
    (max C₂ (Real.sqrt C₇) * U) * Real.sqrt AvgTop
  aInf*SpinTop + 2*K*(max 1 C₂*U)*(C₃*Lc+2)

private theorem clipped_scalar_rate (first second : ℂ)
    {t u δ α m Q U I J E B K M : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hu : 0 ≤ u)
    (huδ : u ≤ δ) (_hδ : 0 ≤ δ) (hδroot : δ ≤ Real.sqrt δ) (hα : 0 ≤ α)
    (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hI : 0 ≤ I) (hJ : 0 ≤ J) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hSpin : ‖second - (m : ℂ) * first‖ ≤
      Real.sqrt (Q*u^2) * U + I*u + 2*J*Real.sqrt (E*δ) + J*Real.sqrt (B*u^2))
    (hFirst : t * ‖first‖ ≤ K) (hMean : |1-α*m| ≤ M*δ) :
    t * ‖first - (α : ℂ) * second‖ ≤
      (α * (Real.sqrt Q*U+I+2*J*Real.sqrt E+J*Real.sqrt B)+K*M) * Real.sqrt δ := by
  have hSpin' : t * ‖second - (m : ℂ) * first‖ ≤
      (Real.sqrt Q*U+I+2*J*Real.sqrt E+J*Real.sqrt B) * Real.sqrt δ := by
    refine (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans (hSpin.trans ?_)
    simp only [Real.sqrt_mul hQ,Real.sqrt_mul hE,Real.sqrt_mul hB,Real.sqrt_sq hu]
    nlinarith only [mul_le_mul_of_nonneg_left (huδ.trans hδroot)
      (by positivity : 0 ≤ Real.sqrt Q*U+I+J*Real.sqrt B)]
  have he := final_pairing_le (first - (α : ℂ) * second) (first - (α : ℂ) * second)
    (first - (α : ℂ) * second) first second ht hα hK
    (by simp : t * ‖(first - (α : ℂ) * second) - (first - (α : ℂ) * second)‖ ≤ 0)
    (by simp : t * ‖(first - (α : ℂ) * second) - (first - (α : ℂ) * second)‖ ≤ 0)
    rfl hSpin' hFirst hMean
  simp only [zero_add] at he
  exact he.trans (by nlinarith only [mul_le_mul_of_nonneg_left hδroot (mul_nonneg hK hM)])

/-- The clipped response pairing at one depth, after the
scale and finite-volume requirements have been imposed. -/
public theorem finish_band_pairing
    (h3 : CorrectorResponseBridge.Stmt) (h12 : OneFormIdentity.Stmt) (h16 : ResponseIdentities.Stmt)
    (h23 : HResolventExistsUnique.Stmt) (h24 : LevelLawChain.Stmt) (h25 : LiftGradient.Weak.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (D : TunedSetup) (hκ : 0 < D.kap) (hb₃ : 3 ≤ D.b) (hOdd : Odd D.b)
    (g : ℝ) (hg : 0 < g) (T : TunedFlow D g) (M : ℕ) (hM₁ : 1 ≤ M)
    (i d l q : ℕ) (hj : i+1+d ≤ M)
    (hq : 1 ≤ q) (hlq : l+q = i) (hiq : i+q = i+1+d)
    (δ u σ σ₀ K K₀ B₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ Lc U HTop aInf : ℝ)
    (hδ : 0 < δ) (_hδ₁ : δ ≤ 1) (hδroot : δ ≤ Real.sqrt δ)
    (hu : 0 < u) (huδ : u ≤ min 1 δ)
    (huB : u ≤ (D.b : ℝ)⁻¹) (huKap : u ≤ ((D.b : ℝ) ^ (2*D.kap))⁻¹)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσone : σ ≤ 1)
    (hK : 0 < K) (hK₀ : 0 < K₀) (hB₁ : 0 < B₁)
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hC₅ : 0 < C₅)
    (hC₆ : 0 < C₆) (hC₇ : 0 < C₇) (hC₈ : 0 < C₈)
    (hLc : 0 < Lc) (hU : 0 < U) (hHTop : 0 ≤ HTop) (haInf : 1 ≤ aInf)
    (hqLag : (q : ℝ) * u^2 ≤ δ) (hLag : (D.b : ℝ) ^ (-(q : ℝ)) ≤ u^32)
    (hKap : (D.b : ℝ) ^ (-(D.kap * (q : ℝ))) ≤ u^16)
    (hWidth : 1 ≤ u^2 * D.ell (i+1+d))
    (hCoupRange : ∀ t, l ≤ t → t ≤ M → 0 ≤ T.coup M t ∧ T.coup M t ≤ Lc*u)
    (hLift : ClippedLiftEstimate D K₀) (hTel : ResponseBandTelescope D g C₄)
    (hAv : CenteredCorrectorEstimate D g C₅) (hIns : TaperInsertionEstimate D g C₆)
    (hRound : SpinRoundTripEstimate D g C₇) (hVar : SpinVarianceEstimate D g C₈)
    (hDen : HasGibbsDensity (gibbsEnergy (D.side M) (T.lam M) g))
    (hHiReg : IsRegularEnergy (flowEnergy D.b D.Q M (T.lam M) g i))
    (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
    (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (hF : IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G)
    (hFin : D.ell (i+1+d)^2 * (sqNorm (T.gibbs M) (wave 0)).toReal⁻¹ ≤ δ)
    (hMobMid : |responseCoeff (T.gibbs M) (wave 0) (Z (D.ell l)) - aInf| ≤ C₃ * T.coup M l + δ)
    (F : TorusField (D.side M) → ℂ) (GF : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (GF₂ : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (hGF : IsWeakGrad (T.gibbs M) F GF) (hGF₂ : HVecDomain (T.gibbs M) GF GF₂)
    (hGFNorm' : Real.sqrt (sqNormField (T.gibbs M) GF).toReal ≤ U)
    (hEnergy' : D.ell (i+1+d) * Real.sqrt (hForm (T.gibbs M) (T.lam M) g GF GF₂ GF GF₂).re ≤ HTop)
    (J : (depthChain D.b D.Q M (T.lam M) g).LinkFamily)
    (hJ : (depthChain D.b D.Q M (T.lam M) g).IsLinkFamily J)
    (v : TorusField (D.levSide M (i+1+d)) → TorusSite (D.levSide M (i+1+d)) → ℂ)
    (clip : ClippedLevelTest (D.levSide M (i+1+d)) (T.law M (i+1+d)) v σ u K B₁ δ)
    (hSide : 3 ≤ D.side M ∧ ∀ t, 1 < D.levSide M t) :
    let j := i+1+d
    let Ch := depthChain D.b D.Q M (T.lam M) g
    let hi := show i ≤ M by omega
    let ht := show i+1+(d+1) ≤ Ch.M+1 by change i+1+(d+1) ≤ M+1; omega
    let Gi := classicalGrad (Ch.spinsTo i hi F)
    let G₁ := Ch.condExpUpField (i+1) (d+1) ht
      (fun φ y => ∑ x, (Ch.blockSum (i+1) (d+1) ht y x : ℂ) * Gi φ x)
    let Gs (φ : TorusField (D.levSide M j)) (y : TorusSite (D.levSide M j)) :=
      (((D.ell i)⁻¹ : ℝ) : ℂ) * G₁ φ y
    let G₂ := Ch.spinsToField j hj (fun φ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF φ x)
    IsWeakGrad (T.law M i) (Ch.spinsTo i hi F) Gi →
    Real.sqrt (sqNormField (T.law M i) Gi).toReal ≤ C₂ * D.ell i * (sqNormField (T.gibbs M) GF).toReal.sqrt →
    (∀ y, MemLp (fun φ => Gs φ y) 2 (T.law M j)) →
    Real.sqrt (sqNormField (T.law M j) Gs).toReal ≤ max 1 C₂ * U →
    Real.sqrt σ * ‖l2InnerField (T.law M j) clip.clipped Gs -
      (aInf : ℂ) * l2InnerField (T.law M j) clip.clipped G₂‖ ≤
      clipped_pairing_constant σ₀ K K₀ B₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ Lc U HTop aInf * Real.sqrt δ := by
  classical
  intro j Ch hi ht Gi G₁ Gs G₂ hGi hGiInitial hGs hG₁'
  let μ := T.gibbs M
  let ν := T.law M j
  have hσpos : 0 < σ := hσ₀.trans_le hσ
  let α (t : ℝ) := responseCoeff μ (wave 0) (Z t)
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  have hb₀ : (0 : ℝ) < D.b := zero_lt_one.trans hb
  have hmono : Monotone D.ell := pow_right_mono₀ hb.le
  have hμ : IsProbabilityMeasure μ := hDen.isProbabilityMeasure
  have hiℓ : 0 < D.ell i := pow_pos hb₀ _
  have hlt : l ≤ i := by omega
  have hit : i+1 ≤ j := by dsimp only [j]; omega
  have hl : l ≤ M := hlt.trans hi
  let VTop := 4*K^2/σ₀
  let Amp := 2*(1+Real.sqrt K₀)
  let JTop := max C₂ (Real.sqrt C₇)*U
  let Ce := (30*Amp)^2
  let Cd := (30+C₆)*Amp^2
  let InsertTop := Real.sqrt VTop*(2*HTop+5*U)+(30*Amp)*U
  let CutTop := 8*(2*C₄*Lc^2+1)*VTop+16*Cd+8*Ce
  let AvgTop := 8*(VTop+(Real.pi^2/4)*B₁)+4*257*VTop+4*(Amp^2*(C₅*Lc)^2+C₈*Amp^2)
  let SpinTop := Real.sqrt (257*VTop)*U+InsertTop+2*JTop*Real.sqrt CutTop+JTop*Real.sqrt AvgTop
  let first (w : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ) := l2InnerField ν w Gs
  let second (w : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ) := l2InnerField ν w G₂
  have hw (y) := (clip.clipped_weak y).1
  let n := D.levSide M j
  let s := D.ell j
  let ri := D.ell i
  let w := clip.clipped
  let a := Amp * u⁻¹ ^ 6 / (n : ℝ)^2
  have ha : 0 ≤ a := by dsimp only [a,Amp]; positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs : 0 < s := pow_pos hb₀ _
  have hu₁ : u ≤ 1 := huδ.trans (min_le_left _ _)
  have huδ' : u ≤ δ := huδ.trans (min_le_right _ _)
  have hu₂ : u^2 ≤ δ := (by nlinarith only [mul_le_mul_of_nonneg_left hu₁ hu.le] : u^2 ≤ u).trans huδ'
  have hWidth' : 1 ≤ u^2 * s := hWidth
  have hRatios := later_profile_scales hb hκ hu hu₁ huB huKap hq hiq hLag hKap
  have hri : ri / s ≤ u^32 := (length_ratio hb₀ hiq).le.trans hLag
  have hri' : ri⁻¹ ≤ u := by
    have hh := inv_anti₀ (pow_pos hb₀ q) ((pow_right_mono₀ hb.le) (show q ≤ i by omega))
    rw [← Real.rpow_natCast (D.b : ℝ), ← Real.rpow_neg hb₀.le] at hh
    exact (hh.trans hLag).trans (by
      calc
        _ = u * u^31 := by ring
        _ ≤ _ := mul_le_of_le_one_right hu.le (pow_le_one₀ hu.le hu₁))
  have hriSmall : ri/s ≤ u := hri.trans (by
    calc
      _ = u * u^31 := by ring
      _ ≤ _ := mul_le_of_le_one_right hu.le (pow_le_one₀ hu.le hu₁))
  have hwSq : (sqNormField ν w).toReal ≤ VTop := by
    dsimp only [VTop]
    exact (le_div_iff₀' hσ₀).mpr
      ((mul_le_mul_of_nonneg_right hσ ENNReal.toReal_nonneg).trans clip.clipped_norm)
  let a₀ := 2 * u⁻¹ ^ 6 / (n : ℝ)^2
  have ha₀ : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  obtain ⟨hθ,hθB,hθG,hθreal,hΘ,hΘnorm⟩ :=
    hLift D.Q M (T.lam M) g hg j hj w hw
      (fun y => (clip.clipped_contDiff y).continuous.measurable)
      (fun φ y => (clip.clipped_pointwise φ y).1) a₀ ha₀
      (fun φ y => (clip.clipped_pointwise φ y).2)
  let hj' : 0+(j+1) ≤ Ch.M+1 := by change 0+(j+1) ≤ M+1; omega
  let hi' : 0+(i+1) ≤ Ch.M+1 := by change 0+(i+1) ≤ M+1; omega
  let Θ (φ : TorusField (D.side M)) (y : TorusSite n) :=
    Ch.condExpDown 0 (j+1) hj' (fun ψ => w (castField (Ch.extSide_spins j) ψ) y) φ
  let θ (y : TorusSite n) (φ : TorusField (D.side M)) := (Θ φ y).re
  have hAmp : (1 + Real.sqrt K₀) * a₀ = a := by dsimp only [a,a₀,Amp]; ring
  have hθB' : ∀ y φ, |θ y φ| ≤ a := by
    have hh : ∀ y φ, |θ y φ| ≤ (1+Real.sqrt K₀)*a₀ := hθB
    rwa [hAmp] at hh
  have hθG' : ∀ y φ, ∑ x, partialAt (θ y) x φ ^ 2 ≤ (a/s)^2 := by
    have hh : ∀ y φ, ∑ x, partialAt (θ y) x φ ^ 2 ≤ (((1+Real.sqrt K₀)*a₀)/s)^2 := hθG
    rwa [hAmp] at hh
  have hθreal' : ∀ φ y, (θ y φ : ℂ) = Θ φ y := hθreal
  have hΘB (φ : TorusField (D.side M)) (y : TorusSite n) : ‖Θ φ y‖ ≤ a := by
    rw [← hθreal' φ y,Complex.norm_real,Real.norm_eq_abs]
    exact hθB' y φ
  have hΘNorm : (sqNormField μ Θ).toReal ≤ VTop := hΘnorm.trans hwSq
  obtain ⟨S,hProfile⟩ := tapered_family_norm_le Ch hOdd j hj (hSide.2 j) u hWidth'
  let V (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := ∑ y, (S.profile y x : ℂ) * Θ φ y
  let V₀ (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) :=
    ∑ y, (Ch.spinBlockSum j hj y x : ℂ) * Θ φ y
  obtain ⟨hV,hV₀,hVNorm,hTaper⟩ := hProfile μ Θ hΘ
  have hVTop : (sqNormField μ V).toReal ≤ VTop := hVNorm.trans hΘNorm
  have hTaper' : (sqNormField μ (V - V₀)).toReal ≤ 257*VTop*u^2 :=
    hTaper.trans ((mul_le_mul_of_nonneg_left hΘNorm (by positivity)).trans_eq (by ring))
  obtain ⟨N₁,U₁,hN₁⟩ := corrector_exists_in_chain h24 h23 D.b D.Q M (T.lam M) g hg (D.ell l) (pow_pos hb₀ _)
  obtain ⟨N₂,U₂,hN₂⟩ := corrector_exists_in_chain h24 h23 D.b D.Q M (T.lam M) g hg ri hiℓ
  obtain ⟨N₃,U₃,hN₃⟩ := corrector_exists_in_chain h24 h23 D.b D.Q M (T.lam M) g hg (D.ell (i+1)) (pow_pos hb₀ _)
  let J₀ := (sqNorm μ (wave 0)).toReal⁻¹
  let mean (n : ℕ) := (α (D.ell n) + D.ell n ^ 2 * J₀)⁻¹
  have hJ₀ : 0 ≤ J₀ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hExp (n : ℕ) (hn : n ≤ j) : D.ell n ^ 2 * J₀ ≤ δ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hb₀.le _) (hmono hn) 2) hJ₀).trans hFin
  have hM₁' := corrector_normalized_moment h16 h3 (T.lam M) g (D.ell l) hg (pow_pos hb₀ _) hμ A Z G hF N₁ U₁ hN₁
  have hM₂' := corrector_normalized_moment h16 h3 (T.lam M) g ri hg hiℓ hμ A Z G hF N₂ U₂ hN₂
  have hM₃' := corrector_normalized_moment h16 h3 (T.lam M) g (D.ell (i+1)) hg (pow_pos hb₀ _) hμ A Z G hF N₃ U₃ hN₃
  have hTele := hTel T M hM₁ l (q+1) (by omega) A Z G hF
  have hCQ (n : ℕ) (hn : n ≤ M) (hln : l ≤ n) : |T.coup M n| ≤ Lc*u :=
    (abs_of_nonneg (hCoupRange n hln hn).1).trans_le (hCoupRange n hln hn).2
  have hNtel := hTele.2.2 (Lc*u) (fun d hd => hCQ (l+d) (by omega) (by omega))
  have hlPlus : l+(q+1) = i+1 := by omega
  rw [hlPlus] at hNtel
  have hMon : α (D.ell l) ≤ α (D.ell (i+1)) := hlPlus ▸ hTele.2.1
  have hRadii : D.ell l ^ 2 ≤ D.ell (i+1)^2 :=
    pow_le_pow_left₀ (pow_nonneg hb₀.le _) (hmono (by omega)) _
  have hMeanGap := corrector_mean_gap hTele.1 hMon hJ₀ hRadii
  have hMeanGap' : mean l - mean (i+1) ≤ (2*C₄*Lc^2+1)*δ := by
    have hq₁' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq₂' : ((q+1 : ℕ) : ℝ) * u^2 ≤ 2*δ := by
      push_cast
      nlinarith only [hqLag, hu₂]
    refine hMeanGap.2.trans ?_
    have h := add_le_add (hNtel.trans (show _ ≤ (2*C₄*Lc^2)*δ from by
      calc
        _ = (C₄*Lc^2)*(((q+1 : ℕ) : ℝ)*u^2) := by ring
        _ ≤ (C₄*Lc^2)*(2*δ) := mul_le_mul_of_nonneg_left hq₂' (by positivity)
        _ = _ := by ring)) (hExp (i+1) hit)
    exact h.trans_eq (by ring)
  have hnext : 2 * ri ^ 2 ≤ D.ell (i+1)^2 := by
    have hb' : (2 : ℝ) ≤ (D.b : ℝ)^2 := by
      have hh : (3:ℝ) ≤ D.b := by exact_mod_cast hb₃
      exact (by norm_num : (2 : ℝ) ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) hh _)
    change 2 * ((D.b : ℝ)^i)^2 ≤ ((D.b : ℝ)^(i+1))^2
    rw [show (D.b : ℝ)^(i+1) = (D.b : ℝ)^i * D.b from pow_succ _ _, mul_pow]
    exact (mul_le_mul_of_nonneg_left hb' (sq_nonneg ((D.b : ℝ)^i))).trans' (le_of_eq (mul_comm _ _))
  have hInsert := hIns hg T M hM₁ hSide.1 hDen l i (i+1) j hlt (Nat.le_succ i) hit hj hnext
    N₁ N₂ N₃ U₁ U₂ U₃ hN₁ hN₂ hN₃ (mean l) (mean i) (mean (i+1)) a u ha hu hu₁
    (fun x => (hM₁'.2.2 x).1) (fun x => (hM₂'.2.2 x).1) (fun x => (hM₃'.2.2 x).1)
    S θ hθ hθB' hθG' GF GF₂ hGF₂
  have hVeq : (fun φ x => ∑ y, ((θ y φ * S.profile y x : ℝ) : ℂ)) = V := by
    funext φ x
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul, hθreal']; exact mul_comm _ _
  let Uc (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := N₂ φ x * V φ x
  let Uc' (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := N₁ φ x * V φ x
  let e (t : ℕ) := (30*a/u)*(D.ell t/s)
  let derr (t : ℕ) := C₆*a^2*(D.b : ℝ)^(-(2*D.kap*((j : ℝ)-t)))
  let card := (Fintype.card (TorusSite n) : ℝ)
  have hCard : card = (n : ℝ)^4 := by simp [card,TorusSite,Fintype.card_pi,ZMod.card]
  have hloc (t : ℕ) (ht : t ≤ i+1) :
      card * (e t)^2 ≤ Ce*u^2 ∧ card*(a*e t+derr t) ≤ Cd*u^2 := by
    rw [hCard]
    exact local_errors_summed hn hu hu₁ (by dsimp only [Amp]; positivity) hC₆.le
      (div_nonneg (pow_nonneg hb₀.le _) hs.le) (Real.rpow_nonneg hb₀.le _) (hRatios t ht).1 (hRatios t ht).2
  have hWidthPos : 0 < u^2*s := mul_pos (pow_pos hu _) hs
  have hInsert' :
      ‖l2InnerField μ (V - Uc) GF‖ ≤
        ri * Real.sqrt (sqNormField μ V).toReal *
        Real.sqrt (2*(hForm μ (T.lam M) g GF GF₂ GF GF₂).re +
          24*(u^2*s)⁻¹^2*(sqNormField μ GF).toReal) +
        Real.sqrt (card*(e i)^2) * Real.sqrt (sqNormField μ GF).toReal ∧
      ∃ U, HVecDomain μ Uc U ∧
        ri^2 * (sqNorm μ (spinDivergence (T.lam M) g Uc U)).toReal +
          (sqNormField μ (Uc' - Uc)).toReal ≤
          8*(mean l - mean (i+1))*(sqNormField μ V).toReal +
            card*(8*((a*e l+derr l)+(a*e (i+1)+derr (i+1))) + 4*((e l)^2+(e i)^2)) := by
    let V' (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) :=
      ∑ y, ((θ y φ * S.profile y x : ℝ) : ℂ)
    have hV' : V' = V := hVeq
    have hh :
        ‖l2InnerField μ (V' - (fun (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) => N₂ φ x * V' φ x)) GF‖ ≤
          ri * Real.sqrt (sqNormField μ V').toReal *
          Real.sqrt (2*(hForm μ (T.lam M) g GF GF₂ GF GF₂).re +
            24*(u^2*s)⁻¹^2*(sqNormField μ GF).toReal) +
          Real.sqrt (card*(e i)^2) * Real.sqrt (sqNormField μ GF).toReal ∧
        ∃ U, HVecDomain μ (fun φ x => N₂ φ x * V' φ x) U ∧
          ri^2 * (sqNorm μ (spinDivergence (T.lam M) g (fun φ x => N₂ φ x * V' φ x) U)).toReal +
            (sqNormField μ ((fun (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) => N₁ φ x * V' φ x) -
              (fun (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) => N₂ φ x * V' φ x))).toReal ≤
            8*(mean l - mean (i+1))*(sqNormField μ V').toReal +
              card*(8*((a*e l+derr l)+(a*e (i+1)+derr (i+1))) + 4*((e l)^2+(e i)^2)) := hInsert
    rwa [hV'] at hh
  have hInsBound : ‖l2InnerField μ (V - Uc) GF‖ ≤ InsertTop * u := by
    have hiQ := cutoff_scaled_energy hiℓ.le hs hu hHTop hU.le
      (corrector_form_nonneg h12 (T.lam M) g hg GF GF₂ hGF₂) ENNReal.toReal_nonneg hEnergy' hGFNorm'
    have hI0 := tapered_cutoff_rate hu hu₁ hHTop hU.le hri
    have heN : Real.sqrt (card*(e i)^2) ≤ (30*Amp)*u := by
      exact (Real.sqrt_le_sqrt (hloc i (Nat.le_succ _)).1).trans_eq (by
        dsimp only [Ce]
        rw [← mul_pow,Real.sqrt_sq (by dsimp only [Amp]; positivity)])
    refine hInsert'.1.trans ?_
    calc
      _ = Real.sqrt (sqNormField μ V).toReal *
          (ri * Real.sqrt (2*(hForm μ (T.lam M) g GF GF₂ GF GF₂).re +
            24*(u^2*s)⁻¹^2*(sqNormField μ GF).toReal)) +
          Real.sqrt (card*(e i)^2) * Real.sqrt (sqNormField μ GF).toReal := by ring
      _ ≤ Real.sqrt VTop * ((2*HTop+5*U)*u) + ((30*Amp)*u)*U :=
        add_le_add (mul_le_mul (Real.sqrt_le_sqrt hVTop) (hiQ.trans hI0) (by positivity) (Real.sqrt_nonneg _))
          (mul_le_mul heN hGFNorm' (Real.sqrt_nonneg _) (by dsimp only [Amp]; positivity))
      _ = _ := by dsimp only [InsertTop]; ring
  obtain ⟨DUc,hUc,hCut⟩ := hInsert'.2
  have hCut' : ri ^ 2 * (sqNorm μ (spinDivergence (T.lam M) g Uc DUc)).toReal +
      (sqNormField μ (Uc' - Uc)).toReal ≤ CutTop * δ := by
    refine hCut.trans ?_
    have hGapPos : 0 ≤ mean l - mean (i+1) := hMeanGap.1
    have hSum : card * (8 * ((a * e l + derr l) + (a * e (i+1) + derr (i+1))) +
        4 * ((e l)^2 + (e i)^2)) ≤ (16*Cd+8*Ce)*u^2 := by
      have hl' := hloc l (hlt.trans (Nat.le_succ i))
      have hi' := hloc i (Nat.le_succ i)
      have ht' := hloc (i+1) le_rfl
      nlinarith only [hl'.1,hl'.2,hi'.1,ht'.2]
    calc
      _ ≤ 8 * ((2*C₄*Lc^2+1)*δ) * VTop + (16*Cd+8*Ce)*u^2 := by
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hMeanGap' (by norm_num))
          hVTop ENNReal.toReal_nonneg (by positivity)) hSum
      _ ≤ _ := by
        dsimp only [CutTop]
        nlinarith only [mul_le_mul_of_nonneg_left hu₂ (by dsimp only [Cd,Ce]; positivity : 0 ≤ 16*Cd+8*Ce)]
  let UpperVar := C₈ * ri^2 * (a/s)^2
  let UpperMean := (C₅*Lc)^2 * u^14
  have hΘGrad (y : TorusSite n) :=
    real_lift_weak_gradient (μ := μ) (a := a/s) (div_nonneg ha hs.le)
      (θ y) (fun φ => Θ φ y) (hθ y) (hΘ y) (fun φ => hθreal' φ y) (hθG' y)
  have heLL : (Ch.extEll 0 / Ch.extEll (0+(i+1)))⁻¹ = ri := by
    rw [Nat.zero_add]
    change (1 / (D.b : ℝ)^i)⁻¹ = ri
    rw [one_div,inv_inv]
    rfl
  have hWvar (y : TorusSite n) :
      ∀ᵐ ψ ∂Ch.extLaw (0+(i+1)), Ch.condVarUp 0 (i+1) hi' (fun φ => Θ φ y) ψ ≤ ENNReal.ofReal UpperVar := by
    have hh := hVar hg T M hM₁ J hJ 0 i hi' (fun φ => Θ φ y)
      (classicalGrad fun φ => Θ φ y) (hΘGrad y).1 ((a/s)^2) (sq_nonneg _) (hΘGrad y).2
    exact hh.mono fun ψ hψ => hψ.trans_eq (congrArg ENNReal.ofReal
      (congrArg (fun t : ℝ => C₈*t^2*(a/s)^2) heLL))
  have hkappa4 : (D.b : ℝ) ^ (-(4 * D.kap * ((i : ℝ)-l))) ≤ u^6 := by
    have hlCast : (l : ℝ) + (q : ℝ) = i := by exact_mod_cast hlq
    have he : -(4 * D.kap * ((i : ℝ)-l)) = (-(D.kap * (q : ℝ))) * (4 : ℝ) := by
      rw [← hlCast]; ring
    rw [he, Real.rpow_mul hb₀.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    refine (pow_le_pow_left₀ (Real.rpow_nonneg hb₀.le _) hKap 4).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hu.le hu₁ (by decide)
  have hWavg (x : TorusSite (D.side M)) :
      (sqNorm (Ch.extLaw (0+(i+1))) (Ch.condExpUp 0 (i+1) hi'
        (fun φ => N₁ φ x - (mean l : ℂ)))).toReal ≤ UpperMean := by
    have hh := hAv hg T M hM₁ l i hlt hi A Z G hF N₁ U₁ hN₁ x
    have hm : (∫ φ, N₁ φ x ∂μ) = (mean l : ℂ) := (hM₁'.2.2 x).1
    change (sqNorm (T.law M i) (Ch.spinsTo i hi
      (fun φ => N₁ φ x - ∫ ψ, N₁ ψ x ∂μ))).toReal ≤ _ at hh
    rw [hm] at hh
    have he {e k : ℕ} (h : e = k) (U : TorusField (Ch.extSide e) → ℂ) :
        sqNorm (Ch.extLaw k) (fun φ => U (castField (congrArg Ch.extSide h.symm) φ)) =
          sqNorm (Ch.extLaw e) U := by subst k; rfl
    have hcast := he (Nat.zero_add (i+1)) (Ch.condExpUp 0 (i+1) hi' (fun φ => N₁ φ x - (mean l : ℂ)))
    refine (congrArg ENNReal.toReal hcast.symm).le.trans (hh.trans ?_)
    have hlC : T.coup M l ≤ Lc*u := (hCoupRange l le_rfl hl).2
    have hnon := (hCoupRange l le_rfl hl).1
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hlC hC₅.le) hkappa4
      (Real.rpow_nonneg hb₀.le _) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by dsimp only [UpperMean]; ring)
  let Hi := flowEnergy D.b D.Q M (T.lam M) g i
  have hHi : Continuous Hi := hHiReg.1.continuous
  have hHiDen : HasGibbsDensity Hi := (hD D.b D.Q M (T.lam M) g hg).2.2.1 i hi
  have hAvg := tapered_clipped_average_le hD hCons h25 D.b D.Q M (T.lam M) g hg hOdd
    (by omega) i d hj (hSide.2 i) Hi rfl hHi hHiDen w (fun y => classicalGrad (fun φ => w φ y))
    clip.clipped_weak hΘ N₁ (mean l) (u^2*s) S
    (fun x => (hM₁'.2.2 x).2.1) a UpperVar UpperMean ha (by dsimp only [UpperVar]; positivity)
      (by dsimp only [UpperMean]; positivity) hΘB hWvar hWavg (fun x => (hM₁'.2.2 x).2.2)
  have hAvgBound : _ ≤ AvgTop * u^2 := hAvg.trans (by
    have hMabs : (mean l)^2 ≤ 1 := pow_le_one₀ hM₁'.1.le hM₁'.2.1
    have hGram : (1/(2*ri))^2 ≤ u^2 := by
      apply pow_le_pow_left₀ (by positivity)
      refine le_trans ?_ hri'
      rw [← one_div ri]
      exact one_div_le_one_div_of_le hiℓ (by linarith only [show 0 ≤ ri from hiℓ.le])
    have hVol := spin_volume_profile Ch j hj
    have hAvgV : (Fintype.card (TorusSite (D.side M)) : ℝ) * (s^2)⁻¹ ^ 2 *
        (2*a^2*UpperMean+2*UpperVar) ≤ 2*(Amp^2*(C₅*Lc)^2+C₈*Amp^2)*u^2 := by
      rw [show (Fintype.card (TorusSite (D.side M)) : ℝ) * (s^2)⁻¹ ^ 2 = (n : ℝ)^4 from hVol]
      have hVarEq : UpperVar = C₈*a^2*(ri/s)^2 := by dsimp only [UpperVar]; ring
      rw [hVarEq]
      exact centered_average_rate hn hu hu₁ (by dsimp only [Amp]; positivity) hC₈.le
        (sq_nonneg _) (div_nonneg hiℓ.le hs.le) hri
    have hBclip : (∑ y, (sqNormField ν (classicalGrad fun φ => w φ y)).toReal) ≤ B₁ :=
      clip.clipped_grad
    have hh := averaged_taper_rate hu.le (ENNReal.toReal_nonneg.trans hΘNorm) ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      hGram (pow_le_pow_left₀ (div_nonneg hiℓ.le hs.le) hriSmall 2) hMabs hΘNorm hBclip hTaper' hAvgV
    exact hh.trans_eq (by dsimp only [AvgTop]; ring))
  have hRound' := hRound hg T M hM₁ J hJ 0 i hi' F GF hGF
  have hRes : Real.sqrt (sqNorm μ (fun φ => F φ -
      Ch.condExpDown 0 (i+1) hi' (Ch.condExpUp 0 (i+1) hi' F) φ)).toReal ≤ ri*JTop := by
    have hh := Real.sqrt_le_sqrt hRound'
    rw [heLL, Real.sqrt_mul (mul_nonneg hC₇.le (sq_nonneg _)), Real.sqrt_mul hC₇.le,
      Real.sqrt_sq hiℓ.le] at hh
    refine hh.trans ?_
    calc
      _ ≤ Real.sqrt C₇ * ri * U := mul_le_mul_of_nonneg_left hGFNorm' (by positivity)
      _ ≤ _ := by
        dsimp only [JTop]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C₂ (Real.sqrt C₇)) hiℓ.le) hU.le).trans_eq (by ring)
  have hGiBd : Real.sqrt (sqNormField (T.law M i) Gi).toReal ≤ ri*JTop :=
    hGiInitial.trans ((mul_le_mul_of_nonneg_left hGFNorm' (by positivity)).trans (by
      dsimp only [JTop]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hiℓ.le) hU.le).trans_eq (by ring)))
  have hUmem := bounded_profile_multiple_memLp N₁ S.profile Θ
    (fun x => (hN₁.2.2.1 x).1.1) hΘ ha hΘB
  have hSpin := clipped_cancellation_le hD hCons h24 h12 h25 D.b D.Q M (T.lam M) g hg hOdd i d hj
    (hSide.2 i) F GF hGF Gi hGi w hw V Uc Uc' DUc hV hUc hUmem
    (mean l) (CutTop*δ) (InsertTop*u) JTop (AvgTop*u^2)
      (by dsimp only [InsertTop,Amp,VTop]; positivity) (by dsimp only [JTop]; positivity)
      (by dsimp only [CutTop,Cd,Ce,VTop]; positivity) (by dsimp only [AvgTop,VTop]; positivity)
      hInsBound hCut' hRes hGiBd hAvgBound
  have hSpin' : ‖second w - (mean l : ℂ) * first w‖ ≤
      Real.sqrt (257*VTop*u^2)*U + InsertTop*u +
        2*JTop*Real.sqrt (CutTop*δ) + JTop*Real.sqrt (AvgTop*u^2) := by
    refine hSpin.trans ?_
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul (Real.sqrt_le_sqrt hTaper') hGFNorm' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      le_rfl) le_rfl) le_rfl
  have hwK : Real.sqrt σ * Real.sqrt (sqNormField ν w).toReal ≤ 2*K := by
    rw [← Real.sqrt_mul hσpos.le]
    exact (Real.sqrt_le_sqrt (clip.clipped_norm.trans_eq (by ring))).trans_eq (Real.sqrt_sq (by positivity))
  have hFirst : Real.sqrt σ * ‖first w‖ ≤ 2*K*(max 1 C₂*U) := by
    have h := norm_l2InnerField_le hw hGs
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul hwK hG₁' (Real.sqrt_nonneg _) (by positivity))
  have hMobMean : |1-aInf*mean l| ≤ (C₃*Lc+2)*δ := by
    have h₁ : |α (D.ell l) - aInf| ≤ C₃*(Lc*δ)+δ :=
      hMobMid.trans (add_le_add (mul_le_mul_of_nonneg_left
        ((hCoupRange l le_rfl hl).2.trans (mul_le_mul_of_nonneg_left huδ' hLc.le)) hC₃.le) le_rfl)
    have h₂ := add_le_add h₁ (hExp l (hlt.trans ((Nat.le_succ _).trans hit)))
    exact (corrector_mobility_error hTele.1 hJ₀).trans (h₂.trans_eq (by ring))
  change Real.sqrt σ * ‖first w - (aInf : ℂ) * second w‖ ≤ _
  exact clipped_scalar_rate (first w) (second w) (Q := 257*VTop) (U := U) (I := InsertTop)
    (J := JTop) (E := CutTop) (B := AvgTop) (K := 2*K*(max 1 C₂*U)) (M := C₃*Lc+2)
    (Real.sqrt_nonneg σ)
    ((Real.sqrt_le_sqrt hσone).trans_eq Real.sqrt_one) hu.le huδ' hδ.le hδroot
    (zero_le_one.trans haInf) (by dsimp only [VTop]; positivity) hU.le
    (by dsimp only [InsertTop,VTop,Amp]; positivity) (by dsimp only [JTop]; positivity)
    (by dsimp only [CutTop,Cd,Ce,VTop]; positivity) (by dsimp only [AvgTop,VTop,Amp]; positivity)
    (by positivity) (by positivity) hSpin' hFirst hMobMean

end Phi44.Proofs
