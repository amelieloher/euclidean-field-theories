module

public import Phi44.Proofs.S12.Transfers.NativeUnweighted
public import Phi44.Proofs.S12.Transfers.Curvature
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.RevDom.Levels
import Phi44.Proofs.S12.RevDom.Spin
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# Unweighted estimate uniformly in the tuned torus

The estimate at paper lines 4070–4074, from the mean-square
transfer, the upper Hessian bound, and the domain of reverse transfers.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix Topology

namespace Phi44.Proofs.Transfers

/-- Under the hypotheses of (T2), the uniform unweighted estimate holds
at all fields, including the identity transfer at zero lag. -/
public theorem tuned_unweighted (hMetric : TransferMeanSquare.Stmt)
    (hBounds : BoundsAtEveryField.Stmt) (hTune : TunedMass.Stmt)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hSpin : SpinPotential.Regular.Stmt)
    (hDom : ChainDomination.Stmt) (hCons : ChainConsistency.Stmt)
    (hRev : ReverseLinkDomain.Stmt) (hFlow : FlowDomain.Stmt) :
    TunedSetup.Eventually fun D => ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
        let Ch := depthChain D.b D.Q M (T.lam M) g
        ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
        ∀ e d (h : e + d ≤ M + 1)
          (F : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
          (∀ i, MemLp (fun ψ => F ψ i) 2 (Ch.extLaw e)) →
          ∀ φ : TorusField (Ch.extSide (e + d)),
            vectorSq (Ch.linkUp J e d h (fun ψ (_ : Unit) => F ψ) φ ()) ≤
              ENNReal.ofReal (K * (Ch.extEll (e + d) / Ch.extEll e) ^ 2) *
                Ch.condSqUp e d h (fun ψ => vectorSq (F ψ)) φ := by
  have hC := tuned_curvature hBounds hTune
  have hMeas := RevDom.measurable_levels hTune hFlow
  unfold TransferMeanSquare.Stmt at hMetric
  unfold ReverseLinkDomain.Stmt at hRev
  unfold TunedSetup.Eventually at hMetric hC hMeas hRev ⊢
  filter_upwards [hMetric, hC, hMeas, hRev] with kap hMetric hC hMeas hRev
  filter_upwards [hMetric, hC, hMeas, hRev] with b hMetric hC hMeas hRev
  intro hb hodd
  let : NeZero b := ⟨hb.ne'⟩
  filter_upwards [hMetric hb hodd, hC hb hodd, hMeas hb hodd, hRev hb hodd]
    with θ hMetric hC hMeas hRev
  intro Q hQ hr
  let : NeZero Q := ⟨hQ.ne'⟩
  filter_upwards [hMetric Q hQ hr, hC Q hQ hr, hMeas Q hQ hr, hRev Q hQ hr]
    with Cbar hMetric hC hMeas hRev
  filter_upwards [hMetric, hC, hMeas, hRev] with K' hMetric hC hMeas hRev
  obtain ⟨C, hC', hMetric⟩ := hMetric
  obtain ⟨B, hB, a, _, hC⟩ := hC
  let K := 1 + C * Real.sqrt (B + C)
  have hK : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg hC'.le (Real.sqrt_nonneg _))
  refine ⟨K, hK, ?_⟩
  filter_upwards [hMetric, hC, hMeas, hRev] with g hMetric hC hMeas hRev
  obtain ⟨hg, hg₁, hC⟩ := hC
  intro T M hM Ch J hJ e d h F hF φ
  have hDom' := hDom b Q M (T.lam M) g hg
  have hDom' (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1) φ :
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e :=
    hDom' e d h φ
  have hm' := hC T M hM
  have hMeas' (i : ℕ) (hi : i ≤ Ch.M) u v :
      Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
        J i p.1 p.2 u v) := by
    cases i with
    | zero =>
      have hm : 0 < 64 + Ch.mass := by exact (by norm_num : (0 : ℝ) < 63).trans_le hm'.1
      exact (RevDom.spin_link_data hSite hSpin hg hm (J 0) hJ.1).2 u v
    | succ j => exact hMeas T M hM J hJ j (Nat.lt_of_succ_le hi) u v
  have hK' (i : ℕ) (hi : i ≤ Ch.M) : Measurable (Ch.stepLaw i hi) :=
    (TwoGrad.backward_step_marginal hCons b Q M (T.lam M) g hg i hi).1
  have hp (i : ℕ) (hi : i ≤ Ch.M) (z : TorusField (Ch.extSide (i + 1))) :
      IsProbabilityMeasure (Ch.stepLaw i hi z) := by
    have hh := (hDom' i 0 (by omega) z).1
    change IsProbabilityMeasure ((Ch.stepLaw i hi z).bind Measure.dirac) at hh
    rwa [Measure.bind_dirac] at hh
  cases d with
  | zero =>
    simp only [ObservationChain.linkUp, ObservationChain.condSqUp, Nat.add_zero,
      div_self (extEll_pos Ch e).ne', one_pow, mul_one]
    exact le_mul_of_one_le_left' (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK)
  | succ d =>
    have hB' := (hm'.2.1 (e + d) (by omega)).2.2.2 φ
    have hgi : extCoupling g (T.coup M) e ≤ 1 := by
      cases e with
      | zero => exact hg₁
      | succ e => exact (hm'.2.1 e (by omega)).2.2.1
    have hGB (v : TorusField (Ch.extSide (e + (d + 1)))) :
        Ch.transferSq J e (d + 1) h v φ ≤
          ENNReal.ofReal (K * (Ch.extEll (e + (d + 1)) / Ch.extEll e) ^ 2) * ∑ i, ‖v i‖ₑ ^ 2 :=
      gram_real_bound Ch J e d h φ hB.le hC'.le hgi _ hB'.2
        (fun v => (hMetric T M hM J hJ e d h φ v).2) v
    apply unweighted_memLp Ch hDom' J hK' hp hMeas' e d h F hF
      (fun G hG d' hd z y => hRev T M hM J hJ e d' hd G hG z y) φ
    intro v
    have h' : e + (d + 1) ≤ Ch.M + 1 := h
    change gramC Ch J e (d + 1) h' v φ ≤ _
    rw [gramC_eq Ch J hK' hMeas' hp e (d + 1) h' v φ, vectorSq_split v, mul_add]
    exact add_le_add (hGB _) (hGB _)

end Phi44.Proofs.Transfers
