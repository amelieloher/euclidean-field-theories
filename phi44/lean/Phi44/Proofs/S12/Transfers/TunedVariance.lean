module

public import Phi44.Proofs.S12.Transfers.TunedUnweighted
public import Phi44.Proofs.S12.Transfers.Variance
public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# The conditional variance conclusion of (T2)

Proposition 12.3, paper line 4044, proved by the decomposition
at lines 4092–4096.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Transfers

/-- The second bound of (T2) at every field, with the stated indexing
and the weak gradient of the observable. -/
public theorem tuned_variance (hMetric : TransferMeanSquare.Stmt) (hChain : ConditionalChainRule.Stmt)
    (hBounds : BoundsAtEveryField.Stmt) (hBL : BrascampLieb.Stmt) (hTune : TunedMass.Stmt)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hSpin : SpinPotential.Regular.Stmt)
    (hDom : ChainDomination.Stmt) (hCons : ChainConsistency.Stmt)
    (hRev : ReverseLinkDomain.Stmt) (hFlow : FlowDomain.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
        let Ch := depthChain D.b D.Q M (T.lam M) g
        ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
        ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1),
          ∀ (F : TorusField (Ch.extSide e) → ℂ)
            (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
            IsWeakGrad (Ch.extLaw e) F GF →
            ∀ φ : TorusField (levelSide D.Q D.b M (e + d)),
              Ch.condVarUp e (d + 1) h F φ ≤
                ENNReal.ofReal (C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2) *
                  Ch.condSqUp e (d + 1) h (fun ψ => ∑ x, ‖GF ψ x‖ₑ ^ 2) φ := by
  have hU := tuned_unweighted hMetric hBounds hTune hSite hSpin hDom hCons hRev hFlow
  have hCurv := tuned_curvature hBounds hTune
  unfold ConditionalChainRule.Stmt at hChain
  unfold TunedSetup.Eventually at hChain hCurv hU ⊢
  filter_upwards [hChain, hCurv, hU] with kap hChain hCurv hU
  filter_upwards [hChain, hCurv, hU, eventually_ge_atTop (2 : ℕ)] with b hChain hCurv hU hb₂
  intro hb hodd
  let : NeZero b := ⟨hb.ne'⟩
  filter_upwards [hChain hb hodd, hCurv hb hodd, hU hb hodd] with θ hChain hCurv hU
  intro Q hQ hr
  let : NeZero Q := ⟨hQ.ne'⟩
  filter_upwards [hChain Q hQ hr, hCurv Q hQ hr, hU Q hQ hr] with Cbar hChain hCurv hU
  filter_upwards [hChain, hCurv, hU] with K' hChain hCurv hU
  obtain ⟨B, _, a, ha, hCurv⟩ := hCurv
  obtain ⟨K, hK, hU⟩ := hU
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let C := 2 * ((min 63 a)⁻¹ * K)
  have hC : 0 < C := mul_pos (by norm_num) (mul_pos (inv_pos.mpr (lt_min (by norm_num) ha)) hK')
  refine ⟨C, hC, ?_⟩
  filter_upwards [hChain, hCurv, hU] with g hChain hCurv hU
  obtain ⟨hg, _, hCurv⟩ := hCurv
  intro T M hM Ch J hJ e d h F GF hF φ
  have hDom' (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1) z :
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h z) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h z ≤ K • Ch.extLaw e :=
    hDom b Q M (T.lam M) g hg e d h z
  have hMeas (i : ℕ) (hi : i ≤ Ch.M) : Measurable (Ch.stepLaw i hi) :=
    (TwoGrad.backward_step_marginal hCons b Q M (T.lam M) g hg i hi).1
  let GFup (n : ℕ) (hn : e + n ≤ Ch.M + 1) :=
    fun z => Ch.linkUp J e n hn (fun ψ (_ : Unit) => GF ψ) z ()
  have hGrad (n : ℕ) (hn : e + n ≤ Ch.M + 1) :
      IsWeakGrad (Ch.extLaw (e + n)) (Ch.condExpUp e n hn F) (GFup n hn) := by
    cases n with
    | zero => exact hF
    | succ n => exact (hChain T M hM J hJ e n hn F GF hF).2.1
  have hGradSq (n : ℕ) (hn : e + n ≤ Ch.M + 1) z :
      vectorSq (GFup n hn z) ≤ ENNReal.ofReal (K * (Ch.extEll (e + n) / Ch.extEll e) ^ 2) *
        Ch.condSqUp e n hn (fun ψ => vectorSq (GF ψ)) z :=
    hU T M hM J hJ e n hn GF hF.2.1 z
  have hh := hCurv T M hM
  have hV := variance_transfer Ch hDom' hBL hSpin hg hh.1 ha hK'.le hb₂ hh.2.2.2
    hMeas e hF GFup hGrad hGradSq (d + 1) h φ
  rw [inv_div]
  exact hV

end Phi44.Proofs.Transfers
