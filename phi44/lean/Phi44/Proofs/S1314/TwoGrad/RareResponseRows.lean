module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.TransferRare
import Phi44.Proofs.S1314.TwoGrad.ResponseRareMoment
import Phi44.Proofs.S1314.TwoGrad.SpinRareMoments
import Phi44.Proofs.S1314.TwoGrad.SpinConditionalGradient
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Rare-event bound for the transferred band response

The weighted transfer estimates and the response-column
moment estimate give the actual integrals in line 5266,
uniformly at all sites of the test torus.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

/-- Step 2's bound on the rare-event second moments of the two
transferred gradients, with the torus normalization explicit. -/
public theorem rare_response_rows_le (hT : TransferOfGradients.Stmt)
    (hChain : ConditionalChainRule.Stmt) (hSpins : SpinsToDomain.Stmt)
    (hRare : CorrectorRandomField.Stmt) (hBridge : CorrectorResponseBridge.Stmt)
    (hIdent : ResponseIdentities.Stmt) (hResp : ResponseFamily.ExistsUnique.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => Odd D.b → ∃ C > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ (i d : ℕ) (hj : i+1+d ≤ M),
      let Cn := depthChain D.b D.Q M (T.lam M) g
      let j := i+1+d
      let hi := show i ≤ M by omega
      let h := show i+1+(d+1) ≤ Cn.M+1 by change i+1+(d+1) ≤ M+1; omega
      let μ := T.gibbs M
      let ν := T.law M j
      1 < D.levSide M j → ∀ J : Cn.LinkFamily, Cn.IsLinkFamily J →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily μ (wave 0) (waveCoeff 0) A Z G →
      ∀ (R r u : ℝ), 1 ≤ r → r ≤ R → 0 < u →
      let α := fun s => responseCoeff μ (wave 0) (Z s)
      1 ≤ α R → 1 ≤ α r → R ^ 2 * (sqNorm μ (wave 0)).toReal⁻¹ ≤ 1 →
      ∀ (NR Nr : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (UR Ur : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector μ (T.lam M) g R NR UR → IsCorrector μ (T.lam M) g r Nr Ur →
      ∀ (F : TorusField (D.side M) → ℂ),
      let GF (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) :=
        (u⁻¹ : ℂ) * (G R φ x / (α R : ℂ) - G r φ x / (α r : ℂ))
      IsWeakGrad μ F GF →
      let Gi := classicalGrad (Cn.spinsTo i hi F)
      (∀ x, MemLp (fun φ => Gi φ x) 2 (T.law M i)) →
      let G₁ := Cn.condExpUpField (i+1) (d+1) h (fun φ y => ∑ x, (Cn.blockSum (i+1) (d+1) h y x : ℂ) * Gi φ x)
      let G₂ := Cn.spinsToField j hj (fun φ y => ∑ x, (Cn.spinBlockSum j hj y x : ℂ) * GF φ x)
      ∀ γ ∈ Set.Ioc (0 : ℝ) 1, C * (1 + |Real.log γ|) * max (D.ell j) R ≤ D.ell M →
      ∀ ρ : ℝ, 0 ≤ ρ → D.ell j / R + R / D.ell j ≤ ρ → D.ell j / r + r / D.ell j ≤ ρ →
      ∀ (y : TorusSite (D.levSide M j)) (E : Set (TorusField (D.levSide M j))),
      MeasurableSet E → ν E ≤ ENNReal.ofReal γ →
      let B := K * u⁻¹ ^ 2 * ρ ^ 6 * γ ^ (1 / 5 : ℝ) * (D.ell j / (D.side M : ℝ)) ^ 4
      (∫ φ in E, ‖(((D.ell i)⁻¹ : ℝ) : ℂ) * G₁ φ y‖ ^ 2 ∂ν) ≤ B ∧
        (∫ φ in E, ‖G₂ φ y‖ ^ 2 ∂ν) ≤ B := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    (transfer_weighted_rows hT hChain hD hCons) (response_increment_rare_moment hRare hD hCons hResp hBridge hIdent))
  intro D ⟨hRows,hMoment⟩ hb
  obtain ⟨c,hc,K,hK,hRows⟩ := hRows hb
  obtain ⟨C,hC,hMoment⟩ := hMoment c hc
  refine ⟨C,hC,K * (16 * C),by positivity,?_⟩
  filter_upwards [hRows,hMoment] with g hRows hMoment
  intro hg T M hM i d hj Cn j hi h μ ν hSide J hJ A Z G hF R r u hr hR hu α hαR hαr hFin
    NR Nr UR Ur hNR hNr F GF hGF Gi hGi G₁ G₂ γ hγ hDep ρ hρ hρR hρr y E hE hProb B
  have hrow := hRows hg T M hM J hJ i d hj hSide F GF hGF hGi y
  have hMom := hMoment hg T M hM R r hr hR A Z G hF hαR hαr hFin NR Nr UR Ur hNR hNr
    u hu j hj E hE γ hγ hProb hDep ρ hρ hρR hρr y
  have hL₂ := transferred_rows_l2 hD hCons hSpins D.b D.Q M (T.lam M) g hg hb i d hj hSide
    GF Gi hGF.2.1 hGi
  let p := levelEmbed (N := D.side M) (D.b ^ j) y
  let w (x : TorusSite (D.side M)) := ENNReal.ofReal (Real.exp (-(2 * c * torusDist x p / D.ell j)))
  let B₀ := 16 * C * u⁻¹ ^ 2 * ρ ^ 6 * γ ^ (1 / 5 : ℝ) * (D.ell j / (D.side M : ℝ)) ^ 4
  have hγpow := Real.rpow_nonneg hγ.1.le (1 / 5 : ℝ)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have h := spin_rare_row_moments_le hD hCons D.b D.Q M (T.lam M) g hg j hj E
    (fun φ => G₁ φ y) (fun φ => G₂ φ y) GF w (D.ell i) K B₀
    (pow_pos (by exact_mod_cast D.b_pos) _) hK.le hB₀ (hL₂.1 y) (hL₂.2.1 y) hGF.2.1
    hMom hrow
  have he : K * B₀ = B := by dsimp only [B₀,B]; ring
  exact he ▸ h

end Phi44.Proofs.TwoGrad
