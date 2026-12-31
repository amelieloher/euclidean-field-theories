module

public import Phi44.Proofs.S12.Transfers.Marginal
public import Phi44.Proofs.S12.Transfers.Rows
public import Phi44.Proofs.S12.Transfers.Curvature
import Phi44.Proofs.S12.RevDom.Levels
import Phi44.Proofs.S12.RevDom.Spin
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S8b.Exports.PredictionChainPairing
import Phi44.Proofs.S8b.Exports.PredictionStepPairing
import Phi44.Proofs.S7b.Mix.Calculus

/-!
# Transfer bound (T1) on tuned tori

The constants are selected from the mean-square transfer and the
curvature estimates before the bare coupling, as in Proposition 12.3.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexConjugate Matrix Topology ContDiff

namespace Phi44.Proofs.Transfers

private theorem difference_pairing {I : Type*} [Fintype I] (v w z : I → ℂ) (r : ℝ) :
    pairing v (fun j => (r : ℂ) * w j - z j) =
      pairing (fun j => (r : ℂ) * v j) w - pairing v z := by
  rw [pairing_real_scale]
  simp only [pairing, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The first conclusion of Proposition 12.3, with exactly the native
laws, extended indices and weak generator domain. -/
public theorem tuned_transfer
    (hMetric : TransferMeanSquare.Stmt) (hChain : ConditionalChainRule.Stmt)
    (hLift : LiftLaw.Stmt) (hBochner : BochnerIdentity.Stmt)
    (hBounds : BoundsAtEveryField.Stmt) (hTune : TunedMass.Stmt)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hSpin : SpinPotential.Regular.Stmt)
    (hDom : ChainDomination.Stmt) (hCons : ChainConsistency.Stmt)
    (hRev : ReverseLinkDomain.Stmt) (hFlow : FlowDomain.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
        let Ch := depthChain D.b D.Q M (T.lam M) g
        ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J → ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1),
          let ratio := Ch.extEll e / Ch.extEll (e + (d + 1))
          ∀ (F : TorusField (Ch.extSide e) → ℂ) (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
            IsWeakGrad (Ch.extLaw e) F GF →
            ∀ (f : TorusField (levelSide D.Q D.b M (e + d)) → ℂ)
              (v : TorusField (levelSide D.Q D.b M (e + d)) → TorusSite (levelSide D.Q D.b M (e + d)) → ℂ)
              (hf : TorusField (levelSide D.Q D.b M (e + d)) → ℂ),
              IsWeakGenerator (levelLaw D.b D.Q M (T.lam M) g (e + d)) f v hf →
              ‖l2InnerField (levelLaw D.b D.Q M (T.lam M) g (e + d)) v (fun φ y =>
                  (ratio : ℂ) * classicalGrad (Ch.condExpUp e (d + 1) h F) φ y -
                    Ch.condExpUpField e (d + 1) h
                      (fun ψ y' => ∑ x, (Ch.blockSum e (d + 1) h y' x : ℂ) * GF ψ x) φ y)‖ ≤
                C * (extCoupling g (T.coup M) e * (sqNormField (levelLaw D.b D.Q M (T.lam M) g (e + d)) v).toReal +
                    (sqNorm (levelLaw D.b D.Q M (T.lam M) g (e + d)) hf).toReal) ^ (1 / 4 : ℝ) *
                  (sqNormField (levelLaw D.b D.Q M (T.lam M) g (e + d)) v).toReal ^ (1 / 4 : ℝ) *
                  Real.sqrt (sqNormField (Ch.extLaw e) GF).toReal := by
  have hCurv := tuned_curvature hBounds hTune
  have hMeas := RevDom.measurable_levels hTune hFlow
  unfold TransferMeanSquare.Stmt at hMetric
  unfold ConditionalChainRule.Stmt at hChain
  unfold BochnerIdentity.Stmt at hBochner
  unfold ReverseLinkDomain.Stmt at hRev
  unfold TunedSetup.Eventually at hMetric hChain hBochner hCurv hMeas hRev ⊢
  filter_upwards [hMetric, hChain, hBochner, hCurv, hMeas, hRev]
    with kap hMetric hChain hBochner hCurv hMeas hRev
  filter_upwards [hMetric, hChain, hBochner, hCurv, hMeas, hRev, eventually_ge_atTop (2 : ℕ)]
    with b hMetric hChain hBochner hCurv hMeas hRev hb₂
  intro hb hodd
  let : NeZero b := ⟨hb.ne'⟩
  filter_upwards [hMetric hb hodd, hChain hb hodd, hBochner hb hodd, hCurv hb hodd, hMeas hb hodd, hRev hb hodd]
    with θ hMetric hChain hBochner hCurv hMeas hRev
  intro Q hQ hr
  let : NeZero Q := ⟨hQ.ne'⟩
  filter_upwards [hMetric Q hQ hr, hChain Q hQ hr, hBochner Q hQ hr, hCurv Q hQ hr, hMeas Q hQ hr, hRev Q hQ hr]
    with Cbar hMetric hChain hBochner hCurv hMeas hRev
  filter_upwards [hMetric, hChain, hBochner, hCurv, hMeas, hRev] with K' hMetric hChain hBochner hCurv hMeas hRev
  obtain ⟨C, hC, hMetric⟩ := hMetric
  obtain ⟨B, hB, a, _, hCurv⟩ := hCurv
  let L := max C (B ^ 2 + 1)
  have hCL : C ≤ L := le_max_left _ _
  have hL₁ : 1 ≤ L := (le_add_of_nonneg_left (sq_nonneg B)).trans (le_max_right _ _)
  have hL : 0 ≤ L := zero_le_one.trans hL₁
  let K := centeredFactor B C L
  have hK : 0 < K := by
    unfold K centeredFactor
    positivity
  refine ⟨Real.sqrt K * L ^ (1 / 4 : ℝ), by positivity, ?_⟩
  filter_upwards [hMetric, hChain, hBochner, hCurv, hMeas, hRev] with g hMetric hChain hBochner hCurv hMeas hRev
  obtain ⟨hg, hg₁, hCurv⟩ := hCurv
  intro T M hM Ch J hJ e d h r F GF hF f v hf hGen
  let m := e + d
  have hm : m ≤ M := by omega
  let μ := Ch.extLaw (e + (d + 1))
  let I := TorusSite (Ch.extSide (e + (d + 1)))
  let H (φ : TorusField (Ch.extSide (e + (d + 1)))) : Matrix I I ℝ := hessian (Ch.H m) φ
  let gi := extCoupling g (T.coup M) e
  have hCurvM := hCurv T M hM
  have hHm := hCurvM.2.1 m hm
  obtain ⟨hgi, hCompare⟩ := hCurvM.2.2.1 m hm e (by omega)
  have hgi₁ : gi ≤ 1 := by
    cases e with
    | zero => exact hg₁
    | succ e => exact (hCurvM.2.1 e (by omega)).2.2.1
  have hSide (j : ℕ) : 1 < Ch.side j := by
    have hh : Even (Ch.side j) := hr.2.2.1.mul_right _
    have hp := Ch.side_pos j
    obtain ⟨k, hk⟩ := hh
    omega
  have hDom' (l n : ℕ) (hn : l + (n + 1) ≤ Ch.M + 1) z :
      IsProbabilityMeasure (Ch.stepLawUp l (n + 1) hn z) ∧
        ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧ Ch.stepLawUp l (n + 1) hn z ≤ K • Ch.extLaw l :=
    hDom b Q M (T.lam M) g hg l n hn z
  have hK' (i : ℕ) (hi : i ≤ Ch.M) : Measurable (Ch.stepLaw i hi) :=
    (TwoGrad.backward_step_marginal hCons b Q M (T.lam M) g hg i hi).1
  have hp (i : ℕ) (hi : i ≤ Ch.M) (z : TorusField (Ch.extSide (i + 1))) :
      IsProbabilityMeasure (Ch.stepLaw i hi z) :=
    exports_stepLaw_probability hFlow b Q M (T.lam M) g hg i hi z
  have hMeas' (i : ℕ) (hi : i ≤ Ch.M) u v :
      Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
        J i p.1 p.2 u v) := by
    cases i with
    | zero =>
      have hm : 0 < 64 + Ch.mass := (by norm_num : (0 : ℝ) < 63).trans_le hCurvM.1
      exact (RevDom.spin_link_data hSite hSpin hg hm (J 0) hJ.1).2 u v
    | succ j => exact hMeas T M hM J hJ j (Nat.lt_of_succ_le hi) u v
  obtain ⟨S, hS₀, hS, hSLaw⟩ := hLift Ch e (d + 1) h
  have hSp := hS (by omega)
  have hSle := liftCov_bound Ch hodd hb₂ e (d + 1) h hS₀ hSLaw
  have hRs := chain_center_rows hFlow hCons hDom hLift b Q M (T.lam M) g hg e d h J S hSp hSLaw hHm.1
    (fun U GU hU => ⟨(hChain T M hM J hJ e d h U GU hU).1,
      (hChain T M hM J hJ e d h U GU hU).2.2⟩)
  have hLow (φ : TorusField (Ch.extSide (e + (d + 1)))) (u : I → ℝ) :
      -(L - 1) * gi * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H φ *ᵥ u) := by
    have hh : u ⬝ᵥ (((-(B * T.coup M m)) • (1 : Matrix I I ℝ)) *ᵥ u) ≤ u ⬝ᵥ (H φ *ᵥ u) :=
      (hHm.2.2.2 φ).1 u
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hh
    have hL' : B * B ≤ L - 1 := by
      have hh := le_max_right C (B ^ 2 + 1)
      change B ^ 2 + 1 ≤ L at hh
      nlinarith only [hh]
    have hle : B * T.coup M m ≤ (L - 1) * gi :=
      (mul_le_mul_of_nonneg_left hCompare hB.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hL' hgi.le)
    simpa only [neg_mul] using (mul_le_mul_of_nonneg_right (neg_le_neg hle) (by
      simpa only [star_trivial] using dotProduct_star_self_nonneg u)).trans hh
  have hHigh (φ : TorusField (Ch.extSide (e + (d + 1)))) (u : I → ℝ) :
      u ⬝ᵥ (H φ *ᵥ u) ≤ B * (u ⬝ᵥ u) := by
    have hh : u ⬝ᵥ (H φ *ᵥ u) ≤ u ⬝ᵥ ((B • (1 : Matrix I I ℝ)) *ᵥ u) :=
      (hHm.2.2.2 φ).2 u
    simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hh
  have hSymm (φ : TorusField (Ch.extSide (e + (d + 1)))) : (H φ).IsSymm :=
    mix_hessian_isSymm hHm.1 φ
  let A := Ch.blockSum e (d + 1) h
  let U (φ : TorusField (Ch.extSide (e + (d + 1)))) :=
    Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) => GF ψ) φ ()
  let P (φ : TorusField (Ch.extSide (e + (d + 1)))) :=
    Ch.condExpUpField e (d + 1) h (fun ψ => act A (GF ψ)) φ
  let W (φ : TorusField (Ch.extSide (e + (d + 1)))) (y : I) := (r : ℂ) * U φ y - P φ y
  have hRule := hChain T M hM J hJ e d h F GF hF
  have hv (j : I) : MemLp (fun φ => v φ j) 2 μ := hGen.1.2.1 j
  have hW (j : I) : MemLp (fun φ => W φ j) 2 μ := by
    have hP : MemLp (fun ψ => act A (GF ψ) j) 2 (Ch.extLaw e) :=
      memLp_finsetSum _ fun i _ => (hF.2.1 i).const_mul _
    exact ((hRule.2.1.2.1 j).const_mul (r : ℂ)).sub
      (exports_condExpUp_memLp hFlow hCons b Q M (T.lam M) g hg e (d + 1) h _ hP).1
  let E := (sqNorm μ hf).toReal
  have hBoch : (∫ φ, quadratic (H φ) (v φ) ∂μ) ≤ E := by
    obtain ⟨⟨U, hU⟩, hB⟩ := hBochner T M hM m hm f v hf hGen
    have hh := hB U hU
    calc
      _ = ∫ φ : TorusField (Ch.extSide (e + (d + 1))),
          (∑ i, ∑ j, conj (v φ i) * (H φ i j : ℂ) * v φ j).re ∂μ :=
        integral_congr_ae (ae_of_all _ fun φ => quadratic_bochner (H φ) (v φ))
      _ ≤ _ := (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans_eq hh.symm
  have hQ₀ (φ : TorusField (Ch.extSide (e + (d + 1)))) :
      0 ≤ quadratic (H φ) (v φ) + L * gi * energy (v φ) :=
    (mul_nonneg hgi.le (energy_nonneg _)).trans
      (covariance_cross (H φ) S (hSymm φ) hS₀ hSle hB.le hL hgi.le hgi₁ (hLow φ) (hHigh φ) (v φ)).1
  have hpt (φ : TorusField (Ch.extSide (e + (d + 1)))) := pointwise_transfer Ch J hK' hp hMeas' hDom'
    e d h φ (H φ) S (hSymm φ) hS₀ hSle hB.le hC.le hCL hgi.le hgi₁ (hLow φ) (hHigh φ)
    (exports_level_probability hFlow b Q M (T.lam M) g hg e (by omega)) hodd hSide
    GF hF.2.1 (fun V hV n hn z j => hRev T M hM J hJ e n hn V hV z j) (v φ) (hRs φ)
    (fun u => hMetric T M hM J hJ e d h φ u)
  have hpt' (φ : TorusField (Ch.extSide (e + (d + 1)))) :
      ‖pairing (v φ) (W φ)‖ₑ ^ 2 ≤
        ENNReal.ofReal (K * (Real.sqrt (energy (v φ)) *
          Real.sqrt (quadratic (H φ) (v φ) + L * gi * energy (v φ)))) *
          Ch.condSqUp e (d + 1) h (fun ψ => vectorSq (GF ψ)) φ := by
    change ‖pairing (v φ) (fun j => (r : ℂ) * U φ j - P φ j)‖ₑ ^ 2 ≤ _
    calc
      _ = ‖pairing (fun j => (r : ℂ) * v φ j) (U φ) - pairing (v φ) (P φ)‖ₑ ^ 2 :=
        congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (difference_pairing (v φ) (U φ) (P φ) r)
      _ ≤ _ := hpt φ
  have hT := marginal_transfer hCons b Q M (T.lam M) g hg e d h v GF W hv hF.2.1 hW hHm.1
    K L gi B E hK.le hL hgi.le ENNReal.toReal_nonneg hHigh hQ₀ hBoch hpt'
  have hW' : W = fun φ y =>
      (r : ℂ) * classicalGrad (Ch.condExpUp e (d + 1) h F) φ y -
        Ch.condExpUpField e (d + 1) h (fun ψ y' => ∑ x, (Ch.blockSum e (d + 1) h y' x : ℂ) * GF ψ x) φ y := by
    funext φ y
    exact congrArg (fun z : ℂ => (r : ℂ) * z - P φ y) (hRule.2.2 φ y).symm
  rw [hW'] at hT
  let N := (sqNormField μ v).toReal
  have hEnergy : L * gi * N + E ≤ L * (gi * N + E) := by
    rw [mul_add, ← mul_assoc]
    exact add_le_add_right ((le_mul_of_one_le_left ENNReal.toReal_nonneg hL₁) : E ≤ L * E) _
  have hE₀ : 0 ≤ gi * N + E := by dsimp only [N, E]; positivity
  refine hT.trans ?_
  have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ L * gi * N + E) hEnergy (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow hL hE₀] at hPow
  change Real.sqrt K * (L * gi * N + E) ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) *
    Real.sqrt (sqNormField (Ch.extLaw e) GF).toReal ≤ _
  calc
    _ ≤ Real.sqrt K * (L ^ (1 / 4 : ℝ) * (gi * N + E) ^ (1 / 4 : ℝ)) * N ^ (1 / 4 : ℝ) *
        Real.sqrt (sqNormField (Ch.extLaw e) GF).toReal :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow (Real.sqrt_nonneg _)) (by positivity)) (Real.sqrt_nonneg _)
    _ = _ := by
      change _ = (Real.sqrt K * L ^ (1 / 4 : ℝ)) * (gi * N + E) ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) * _
      ring

end Phi44.Proofs.Transfers
