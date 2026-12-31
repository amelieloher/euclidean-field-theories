module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.RareEventShift
import Phi44.Proofs.S1314.TwoGrad.LevelSymmetry
import Phi44.Proofs.S1314.TwoGrad.MeanMap
import Phi44.Proofs.S1314.TwoGrad.ShiftLaws
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Rare-event bound for any center

The estimate at line 5266 is applied after translating the
event and the corrector to the center of the test block.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem levelEmbed_neg_of_side {s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    (h : L = s * N) (y : TorusSite N) :
    levelEmbed (N := L) s (-y) = -levelEmbed (N := L) s y := by
  subst L
  have he (y : TorusSite N) : levelEmbed (N := s * N) s y = scaleSite s y := by
    funext j
    simp [scaleSite, levelEmbed, mul_comm]
  rw [he, he]
  let F : TorusSite N →+ TorusSite (s * N) :=
    ⟨⟨scaleSite s, by funext j; simp [scaleSite]⟩, scaleSite_add⟩
  exact F.map_neg y

/-- Lemma 14.3(i) translated to every coarse site, in the form
required for the rare-event contribution of the clipped test. -/
public theorem corrector_rare_moment (hRare : CorrectorRandomField.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hResp : ResponseFamily.ExistsUnique.Stmt) (hBridge : CorrectorResponseBridge.Stmt) :
    TunedSetup.Eventually fun D => ∀ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ R : ℝ, 1 ≤ R →
      ∀ (j : ℕ) (hj : j ≤ M) (E : Set (TorusField (D.levSide M j))), MeasurableSet E →
      ∀ γ ∈ Set.Ioc (0 : ℝ) 1, T.law M j E ≤ ENNReal.ofReal γ →
      C * (1 + |Real.log γ|) * max (D.ell j) R ≤ D.ell M →
      ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g R N GN →
      ∀ y : TorusSite (D.levSide M j),
      let C' := depthChain D.b D.Q M (T.lam M) g
      let p := levelEmbed (N := D.side M) (D.b ^ j) y
      ENNReal.ofReal ((D.ell j ^ 4)⁻¹) *
        ∫⁻ ψ in E, ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x p / D.ell j))) * ‖N φ x‖ₑ ^ 2
          ∂C'.spinsLawGiven j hj ψ ∂T.law M j ≤
        ENNReal.ofReal (C * (D.ell j / R + R / D.ell j) ^ 6 * γ ^ (1 / 5 : ℝ)) := by
  refine MobilityAux.tunedEventually_mono ?_ hRare
  intro D hRare c hc
  obtain ⟨C,hC,h⟩ := hRare c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with g h
  intro hg T M hM R hR j hj E hE γ hγ hProb hDepth N GN hN y C' p
  let a : TorusSite (C'.side j) := -(y : TorusSite (C'.side j))
  let E' := (fun (φ : TorusField (C'.side j)) x => φ (x + a)) ⁻¹' E
  have hE' : MeasurableSet E' := by
    have hm : Measurable fun (φ : TorusField (C'.side j)) x => φ (x + a) := by fun_prop
    exact hm hE
  have hS := depthChain_level_symmetric hD D.b D.Q M (T.lam M) g hg
  have hh := corrector_rare_integral_shift hD hCons hResp hBridge D.b D.Q M (T.lam M) g hg j hj hS
    a E hE c (D.ell j) R (zero_lt_one.trans_le hR) N GN hN
  have hp : -levelEmbed (N := D.side M) (D.b ^ j) a = p := by
    change -levelEmbed (N := C'.side 0) (C'.b ^ j) (-y) = levelEmbed (N := C'.side 0) (C'.b ^ j) y
    exact (congrArg Neg.neg (levelEmbed_neg_of_side (spinSide_eq C' j hj) (y : TorusSite (C'.side j)))).trans (neg_neg _)
  have hprob : T.law M j E' = T.law M j E := hh.1
  have ht := (h T M hM).1 R hR j hj E' hE' γ hγ (hprob.trans_le hProb) hDepth N GN hN
  have hEq := hh.2
  change (∫⁻ ψ in E, ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp
      (-(2 * c * torusDist x (-levelEmbed (N := D.side M) (D.b ^ j) a) / D.ell j))) * ‖N φ x‖ₑ ^ 2
        ∂C'.spinsLawGiven j hj ψ ∂T.law M j) =
    ∫⁻ ψ in E', ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp
      (-(2 * c * torusDist x 0 / D.ell j))) * ‖N φ x‖ₑ ^ 2
        ∂C'.spinsLawGiven j hj ψ ∂T.law M j at hEq
  rw [hp] at hEq
  exact (le_of_eq (congrArg (ENNReal.ofReal ((D.ell j ^ 4)⁻¹) * ·) hEq)).trans ht

end Phi44.Proofs.TwoGrad
