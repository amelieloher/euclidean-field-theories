module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Proofs.S1314.Ratio.Prediction
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.Ratio.RealDuality
import Phi44.Proofs.S1314.Ratio.GradLinear
import Phi44.Proofs.S1314.Ratio.TestBounds
import Phi44.Proofs.S1314.Ratio.TestAlgebra
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.Cubic.TunedEnergy
import Phi44.Proofs.S12.Step.GradientDifference
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.TwoGrad.ScaleBounds
import Phi44.Proofs.S12.Step.Exports
import Phi44.Proofs.S12.Step.PredictionGradient
import Phi44.Proofs.S12.Step.PredictionSector
import Phi44.Proofs.S12.Step.Orthogonality
import Phi44.Proofs.S12.Step.Duality
import Phi44.Proofs.S12.Step.PairingLinear
import Phi44.Proofs.S12.Step.Force
import Phi44.Proofs.S12.Step.TestCombination
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S12.Spectral.Response
import Phi44.Proofs.S1314.Cubic.LowRateTerms
import Phi44.Proofs.S1314.Cubic.FieldMoments

/-!
# The projected response at zero momentum

The tested equations at the two lengths are combined as in lines
5342–5348. The only extensive correction is the inverse squared
norm of the spin wave, bounded using (S4).
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.Ratio

open S12Step TwoGrad MobilityAux

private theorem tuned_base_parameters :
    TunedSetup.Eventually fun D => Odd D.b ∧ 3 ≤ D.b := by
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
  intro _ ho
  exact Eventually.of_forall fun _ _ _ _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨ho, hb⟩

private theorem sqrt_ratio {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R) :
    Real.sqrt (ℓ ^ 2 / R ^ 2) = ℓ / R := by
  rw [← div_pow, Real.sqrt_sq (div_nonneg hℓ.le hR.le)]

/-- The conditional-mean error from (5268) with the source coefficient
`ᾱ/α_{R'}` still in place. -/
public theorem torus_projection_comparison
    (hTest : TestedEquation.Stmt) (hT : TransferOfGradients.Stmt)
    (hAvg : AveragedGradients.Stmt) (hUp : ResponseUpToWavelength.Stmt)
    (hId : ResponseIdentities.Stmt) (hFam : ResponseFamily.ExistsUnique.Stmt)
    (hForm : FormResolvent.ExistsUnique.Stmt) (hTune : TunedMass.Stmt) (hExp : FlowExports.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M m k : ℕ), 1 ≤ M → m ≤ M → 1 ≤ k → 4 * k ≤ m →
      ∀ (R : ℝ), R ∈ Icc (D.ell m) (D.ell (m + 1)) →
      let j := m - k
      let i := m - 2 * k
      let r := D.ell i
      let ℓ := D.ell j
      let σ := ℓ ^ 2 / R ^ 2
      let t := Real.sqrt σ
      let q := T.coup M m
      ∀ (hj : j ≤ M) (L γ : ℝ), 1 ≤ L → 0 ≤ γ → T.coup M j ≤ σ →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let μ := T.gibbs M
      let μj := T.law M j
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily μ (wave 0) (waveCoeff 0) A Z G →
      let W (s : ℝ) := nonlinearResponse μ (wave 0) (Z s)
      let α (s : ℝ) := responseCoeff μ (wave 0) (Z s)
      1 ≤ α R → 1 ≤ α r →
      let F (φ : TorusField (D.side M)) := ((q⁻¹ : ℝ) : ℂ) *
        (W R φ / (α R : ℂ) - W r φ / (α r : ℂ))
      let GF (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := ((q⁻¹ : ℝ) : ℂ) *
        (G R φ x / (α R : ℂ) - G r φ x / (α r : ℂ))
      let S := sectorPerp μj (0 : TorusSite (D.levSide M j))
      (∀ (z f : TorusField (D.levSide M j) → ℂ)
          (v : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
        (∀ ψ, (z ψ).im = 0) → z ∈ S → sqNorm μj z ≤ 1 →
        IsFormResolvent μj S (L * σ) z f v →
        t * ‖l2InnerField μj v (Ch.gradDifference j hj L F GF)‖ ≤ γ) →
      ∀ (f₀ : TorusField (D.levSide M j) → ℂ)
        (v₀ : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
        IsFormResolvent μj S (L * σ) (Ch.source 0 j hj) f₀ v₀ →
        let rate := (D.b : ℝ) ^ (-(4 * D.kap * (k : ℝ)))
        Real.sqrt (sqNorm μj (fun ψ => Ch.spinsTo j hj (W R) ψ / ((α R : ℂ) * (q : ℂ) * (R : ℂ)) -
          (((L / α r * t / q : ℝ) : ℂ)) * f₀ ψ)).toReal ≤
          2 * γ + C * (1 + L) * (r / R + rate + ℓ ^ 2 / (t * D.ell M ^ 2)) := by
  refine tunedEventually_mono ?_ (tunedEventually_and tuned_base_parameters
    (tunedEventually_and (tuned_inputs hTune hExp) (tunedEventually_and (tuned_response_exports hExp)
      (tunedEventually_and (tuned_zero_prediction hExp) (tunedEventually_and hTest
        (tunedEventually_and hAvg (tunedEventually_and hUp hT)))))))
  rintro D ⟨⟨ho, hb3⟩, ⟨c, hc, Cg, hCg, B, hB, hInput⟩, ⟨_, _, hExp⟩, ⟨Cp, hCp, hPred⟩,
    ⟨Ct, hCt, hTest⟩, ⟨Ca, hCa, hAvg⟩, ⟨Cu, hCu, hUp⟩, ⟨_, _, Cv, hCv, hTr⟩⟩
  let ρ := 2 * Cg / c
  let C := 2 * Ct * ρ * (Cu + Ca * Cu + Cp * B) + 1
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hInput, hExp, hPred, hTest, hAvg, hUp, hTr] with g hInput hExp hPred hTest hAvg hUp hTr
  intro hg T M m k hM hmM hk hkm R hR j i r ℓ σ t q hj L γ hL hγ hqσ Ch μ μj J hJ A Z G hF
    W α hαR hαr F GF S hDpair f₀ v₀ hf₀ rate
  have hb₀ : 0 < (D.b : ℝ) := Nat.cast_pos.mpr D.b_pos
  have hℓ : 0 < ℓ := pow_pos hb₀ _
  have hr : 0 < r := pow_pos hb₀ _
  have hR₀ : 0 < R := (pow_pos hb₀ m).trans_le hR.1
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have ht : 0 < t := Real.sqrt_pos.mpr hσ
  have ht_eq : t = ℓ / R := sqrt_ratio hℓ hR₀
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 < L * σ := mul_pos hL₀ hσ
  have hαR₀ : 0 < α R := zero_lt_one.trans_le hαR
  have hαr₀ : 0 < α r := zero_lt_one.trans_le hαr
  have hi : i ≤ j := by dsimp [i, j]; omega
  have hiM : i ≤ M := hi.trans hj
  obtain ⟨hSize, hX, _, hXinv⟩ := hInput T M hM
  have hq : 0 < q := (by positivity : 0 < c / (g⁻¹ + m)).trans_le (hSize m hmM).1
  have hgj : 0 < T.coup M j := (by positivity : 0 < c / (g⁻¹ + j)).trans_le (hSize j hj).1
  have hgi : 0 < T.coup M i := (by positivity : 0 < c / (g⁻¹ + i)).trans_le (hSize i hiM).1
  have hCoup (n : ℕ) (hn : i ≤ n) (hnM : n ≤ M) : T.coup M n ≤ ρ * q :=
    coupling_compare_of_two_le hc hCg.le hg (by dsimp [i] at hn; omega)
      (hSize m hmM).1 (hSize n hnM).2
  obtain ⟨hProb, hMom, hEx⟩ := hExp T M hM
  let instRatioProjectionSpinProb : IsProbabilityMeasure μ := hProb
  have hσ₁ : σ ≤ 1 := by
    have hℓR : ℓ ≤ R := (pow_le_pow_right₀ (by exact_mod_cast D.b_pos) (Nat.sub_le m k)).trans hR.1
    change ℓ ^ 2 / R ^ 2 ≤ 1
    rw [← div_pow]
    exact pow_le_one₀ (div_nonneg hℓ.le hR₀.le) ((div_le_one hR₀).mpr hℓR)
  let Y := wave (0 : TorusSite (D.levSide M j))
  let H : TorusField (D.levSide M j) → ℝ := flowEnergy D.b D.Q M (T.lam M) g j
  let LY : TorusField (D.levSide M j) → ℂ := generator H Y
  obtain ⟨_, hH, _, hEY⟩ := hEx j hj
  obtain ⟨hY, _, hLY⟩ := hEY 0
  have hLY := (hLY hgj.le (hqσ.trans hσ₁)).1
  let P : TorusField (D.levSide M j) → ℂ := Ch.spinsTo j hj (W R)
  let P' : TorusField (D.levSide M j) → ℂ := Ch.spinsTo j hj (W r)
  let Xp : TorusField (D.levSide M j) → ℂ := Ch.spinsTo j hj (wave 0)
  let nX := (sqNorm μ (wave 0)).toReal
  let Xforce (ψ : TorusField (D.levSide M j)) : ℂ := ((ℓ / nX : ℝ) : ℂ) * Xp ψ
  let dW (s : ℝ) := nonlinearResponseGrad μ (wave 0) (Z s) (G s) (waveCoeff 0)
  have hWeakW (s : ℝ) (hs : 0 < s) : IsWeakGrad μ (W s) (dW s) := by
    have h := weakGrad_lincomb (hF s hs).2.1 (S12Exist.waveWeakGrad (μ := μ) hX) 1 (-(α s : ℂ))
    change IsWeakGrad μ (fun φ => Z s φ - (α s : ℂ) * wave 0 φ)
      (fun φ x => G s φ x - (α s : ℂ) * waveCoeff 0 x)
    simpa only [one_mul, neg_mul, sub_eq_add_neg] using h
  have hP : MemLp P 2 μj := (spinsTo_memLp hD hCons hg j hj _ (hWeakW R hR₀).1).1
  have hP' : MemLp P' 2 μj := (spinsTo_memLp hD hCons hg j hj _ (hWeakW r hr).1).1
  have hSpinSite (x : TorusSite (D.side M)) : MemLp (fun φ => (φ x : ℂ)) 2 μ := by
    refine Complex.ofRealCLM.comp_memLp' (f := fun φ : TorusField (D.side M) => φ x) ?_
    have hm : AEStronglyMeasurable (fun φ : TorusField (D.side M) => φ x) μ :=
      (measurable_pi_apply x).aestronglyMeasurable
    change eLpNorm (fun φ : TorusField (D.side M) => φ x) 2 μ < ∞
    have he := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hm
    exact he.trans_lt (by
      norm_num only [ENNReal.toReal_ofNat]
      exact ((hMom 2 le_rfl).2 x).trans_lt ENNReal.ofReal_lt_top)

  have hfold : foldMomentum (0 : TorusSite (D.side M)) = (0 : TorusSite (D.levSide M j)) :=
    cubic_foldMomentum_zero
  have hPS : P ∈ S := by
    refine ⟨hY, hP, ?_, ?_⟩
    · have hsec := S12Spectral.nonlinearSector hFam (T.lam M) g hg 0 hF hR₀
      have hh := spinsTo_inSector hD hCons hDom hg j hj
        (fun n hn => (hEx n hn).2.2.1) 0 (W R) (hWeakW R hR₀).1 hsec
      change InSector μj (foldMomentum (0 : TorusSite (D.side M))) P at hh
      rwa [hfold] at hh
    · exact spinsTo_wave_orthogonal hD hCons hg j hj (W R) 0 (hWeakW R hR₀).1
        (hId (D.side M) (T.lam M) g hg 0 A Z G hF R hR₀).2.1 hSpinSite hY
  have hScoreIn (n : ℕ) (hn : n < M) : ∃ K : ℝ≥0∞, K < ∞ ∧
      (∀ F G, IsWeakGrad (Ch.extLaw (n + 1)) F G → ∀ ψ,
        Ch.condVarUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega) F ψ ≤
          K * Ch.condSqUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega)
            (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ) ∧
      (∀ x : TorusSite (Ch.side n), MemLp (fun φ => (φ x : ℂ)) 2 (Ch.extLaw (n + 1))) := by
    refine ⟨ENNReal.ofReal (Cv * (Ch.extEll (n + 1) / Ch.extEll (n + 1 + (0 + 1)))⁻¹ ^ 2),
      ENNReal.ofReal_lt_top, (hTr T M hM J hJ (n + 1) 0 (by omega)).2.2, fun x => ?_⟩
    let instRatioProjectionLevelProb : IsProbabilityMeasure (levelLaw D.b D.Q M (T.lam M) g n) := (hEx n hn.le).1
    exact Complex.ofRealCLM.comp_memLp' (cubic_levelLaw_all_moments hMom n hn.le x 2)
  have hj₀ : 0 < j := by dsimp [j]; omega
  have hGradP (s : ℝ) (hs : 0 < s) :=
    spinsTo_gradient_of_positive hD hCons hDom hg j hj hj₀ hScoreIn (W s) (hWeakW s hs).1
  obtain ⟨hXp, hXpN⟩ := hPred T M hM j hj hgj.le
  have hXf : MemLp Xforce 2 μj := hXp.const_mul _
  have hXfProj : Real.sqrt (sqNorm μj (perpPart μj Y Xforce)).toReal ≤
      (Cp * B) * ℓ ^ 2 * T.coup M j / D.ell M ^ 2 := by
    -- Projection is linear over the deterministic normalization of the wave.
    have he : perpPart μj Y Xforce =
        fun ψ => ((ℓ / nX : ℝ) : ℂ) * perpPart μj Y Xp ψ := by
      unfold perpPart
      have h := scalar_pairing_lincomb hY hXp hXp ((ℓ / nX : ℝ) : ℂ) 0
      simp only [zero_mul, add_zero] at h
      change l2Inner μj Y Xforce = _ at h
      rw [h]
      funext ψ
      simp only [Xforce]
      ring
    rw [he, scalar_norm_mul (exports_memLp_perpPart hY hXp)]
    have hnX : 0 ≤ ℓ / nX := div_nonneg hℓ.le ENNReal.toReal_nonneg
    rw [Complex.norm_real, Real.norm_of_nonneg hnX]
    calc
      _ ≤ (ℓ / nX) * (Cp * ℓ * T.coup M j) := mul_le_mul_of_nonneg_left hXpN hnX
      _ = nX⁻¹ * (Cp * ℓ ^ 2 * T.coup M j) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hXinv
          (by positivity : 0 ≤ Cp * ℓ ^ 2 * T.coup M j)
        exact h.trans_eq (by ring)
  let Mavg := Ch.spinsToField j hj fun φ y =>
    ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * (G r φ x - waveCoeff 0 x)
  have hGavg (x : TorusSite (D.side M)) : MemLp (fun φ => G r φ x - waveCoeff 0 x) 2 μ :=
    ((hF r hr).2.1.2.1 x).sub (memLp_const _)
  have hMavg (y : TorusSite (D.levSide M j)) : MemLp (fun ψ => Mavg ψ y) 2 μj :=
    (spinsTo_memLp hD hCons hg j hj _ (memLp_finsetSum _ fun x _ => (hGavg x).const_mul _)).1
  have hup := hUp T M hM i hiM 0 (by rw [zero_torus_dispersion]; positivity) A Z G hF
  have hCup := (hup.2.1 r ⟨le_rfl, pow_le_pow_right₀ (by exact_mod_cast D.b_pos) (Nat.le_succ _)⟩).1
  have hP'bd : Real.sqrt (sqNorm μj P').toReal ≤ (Cu * ρ) * q * r := by
    have h := (spinsTo_memLp hD hCons hg j hj _ (hWeakW r hr).1).2.trans hCup
    have h' := cubic_sqrt_toReal_le (by positivity : 0 ≤ Cu * T.coup M i * r) h
    exact h'.trans (by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hCoup i le_rfl hiM) hCu.le) hr.le
      linarith only [hh])
  have hAvgbd : Real.sqrt (sqNormField μj Mavg).toReal ≤ (Ca * Cu * ρ) * rate * q := by
    have h := hAvg T M hM 0 A Z G hF i (fun n => Cu * T.coup M n) hup.1 i le_rfl j hi hj
    have hki : (j : ℝ) - i = k := by
      have he : i + k = j := by dsimp [i, j]; omega
      exact sub_eq_of_eq_add (by exact_mod_cast (Nat.add_comm i k ▸ he).symm)
    rw [hki] at h
    have hproj := cubic_spinsTo_block_after_average hCons D.b D.Q M ho (T.lam M) g hg j hj _ hGavg
    have h' := cubic_sqrt_toReal_le
      (by dsimp [rate]; positivity : 0 ≤ Ca * (Cu * T.coup M i) * rate) (hproj.trans h.1)
    exact h'.trans (by
      have hc := mul_le_mul_of_nonneg_left (hCoup i le_rfl hiM) (show 0 ≤ Ca * Cu * rate by positivity)
      linarith only [hc])
  have hTestF : 1 / 2 ≤ L := (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hL
  let u (ψ : TorusField (D.levSide M j)) : ℂ := P ψ / ((α R : ℂ) * (q : ℂ) * (R : ℂ))
  let w (ψ : TorusField (D.levSide M j)) : ℂ := ((L / α r * t / q : ℝ) : ℂ) * f₀ ψ
  have hu : MemLp u 2 μj := hP.mul_const _
  have hw : MemLp w 2 μj := hf₀.2.2.1.1.const_mul _
  have hErr : (fun ψ => u ψ - w ψ) ∈ S := by
    have h := sectorPerp_lincomb hPS hf₀.2.1 ((α R : ℂ) * (q : ℂ) * (R : ℂ))⁻¹
      (-((L / α r * t / q : ℝ) : ℂ))
    simpa only [u, w, div_eq_mul_inv, mul_comm (P _), neg_mul, sub_eq_add_neg] using h
  have hCoeff : ∀ z ∈ S, (∀ ψ, (z ψ).im = 0) → sqNorm μj z ≤ 1 →
      ‖l2Inner μj z (fun ψ => u ψ - w ψ)‖ ≤
        γ + Ct * (Cu * ρ * (r / R) + L *
          ((Ca * Cu * ρ) * rate + (Cp * B * ρ) * ℓ ^ 2 / (t * D.ell M ^ 2))) := by
    intro z hz hzreal hzn
    have hDens : HasGibbsDensity H := (hD D.b D.Q M (T.lam M) g hg).2.2.1 j hj
    obtain ⟨f, v, hf⟩ := (hForm (D.levSide M j) H hH.continuous hDens 0 hY (L * σ)
      hs z hz.2.1).1
    have hf' : IsFormResolvent μj (sectorPerp μj (foldMomentum (0 : TorusSite (D.side M))))
        (L * σ) z f v := by rwa [hfold]
    have hz' : z ∈ sectorPerp μj (foldMomentum (0 : TorusSite (D.side M))) := by rwa [hfold]
    obtain ⟨⟨wGen, hwGen⟩, hNorms, hMain, hOld⟩ :=
      hTest T M hM 0 A Z G hF j hj L hTestF R hR₀ hqσ z hz' hzn f v hf'
    have hNorm := hNorms wGen hwGen
    change σ * Real.sqrt (sqNorm μj f).toReal + t * Real.sqrt (sqNormField μj v).toReal +
      Real.sqrt (sqNorm μj wGen).toReal ≤ Ct at hNorm
    have hfNorm : σ * Real.sqrt (sqNorm μj f).toReal ≤ Ct := by
      linarith only [hNorm, mul_nonneg ht.le (Real.sqrt_nonneg (sqNormField μj v).toReal),
        Real.sqrt_nonneg (sqNorm μj wGen).toReal]
    have hvNorm : t * Real.sqrt (sqNormField μj v).toReal ≤ Ct := by
      linarith only [hNorm, mul_nonneg hσ.le (Real.sqrt_nonneg (sqNorm μj f).toReal),
        Real.sqrt_nonneg (sqNorm μj wGen).toReal]
    have hwNorm : Real.sqrt (sqNorm μj wGen).toReal ≤ Ct := by
      linarith only [hNorm, mul_nonneg hσ.le (Real.sqrt_nonneg (sqNorm μj f).toReal),
        mul_nonneg ht.le (Real.sqrt_nonneg (sqNormField μj v).toReal)]
    let Dp (s : ℝ) := l2InnerField μj v (Ch.gradDifference j hj L (W s) (dW s))
    let Mean := l2Inner μj z P
    let Old := l2Inner μj (fun ψ => -wGen ψ) P'
    let Avg := l2InnerField μj v Mavg
    let Force := l2Inner μj f LY
    let Pred := l2Inner μj f Xforce
    let Source := l2Inner μj z f₀
    have hfLp := hf.2.2.1.1
    have hmain : Mean / (ℓ : ℂ) - Dp R = (L : ℂ) * ((α R : ℂ) * Force + Pred) := by
      have he : (fun ψ => (α R : ℂ) * LY ψ +
          (ℓ : ℂ) * Xp ψ / (nX : ℂ)) = fun ψ => (α R : ℂ) * LY ψ + 1 * Xforce ψ := by
        funext ψ
        simp only [Xforce, Complex.ofReal_div, one_mul]
        ring
      simp only [cubic_foldMomentum_zero, zero_block_symbol, Complex.ofReal_one, mul_one] at hMain
      change Mean / (ℓ : ℂ) - Dp R =
        (L : ℂ) * l2Inner μj f (fun ψ => (α R : ℂ) * LY ψ + (ℓ : ℂ) * Xp ψ / (nX : ℂ)) at hMain
      have hlin := scalar_pairing_lincomb (μ := μj) hfLp hLY hXf ((α R : ℂ)) 1
      refine hMain.trans (congrArg ((L : ℂ) * ·) ?_)
      exact (congrArg (l2Inner μj f) he).trans (hlin.trans (by rw [one_mul]; rfl))
    have hold : Dp r = Old / (ℓ : ℂ) - (L : ℂ) * Avg - (L : ℂ) * ((α r : ℂ) - 1) * Force := by
      have hh := hOld wGen hwGen r hr
      simp only [cubic_foldMomentum_zero, zero_block_symbol, Complex.ofReal_one, mul_one, Complex.ofReal_sub] at hh
      exact hh
    have hsrc : Source = Force + Pred := by
      change l2Inner μj z f₀ = _
      have hres : IsFormResolvent μj S (L * σ) z f v := hf
      rw [← resolvent_pairing hres hf₀]
      have hsrc' : Ch.source 0 j hj = perpPart μj Y (LY + Xforce) := by
        unfold ObservationChain.source
        simp only [cubic_foldMomentum_zero, zero_block_symbol, Complex.ofReal_one, one_mul]
        apply congrArg (perpPart μj Y)
        rfl
      have hproj := pairing_perpPart (μ := μj) hY (hLY.add hXf) hfLp hf.2.1.2.2.2
      refine (congrArg (l2Inner μj f) hsrc').trans (hproj.trans ?_)
      have hLY' : MemLp LY 2 μj := hLY
      have hh := scalar_pairing_lincomb (μ := μj) hfLp hLY' hXf 1 1
      simp only [one_mul] at hh
      exact hh
    have hcp : l2InnerField μj v (Ch.gradDifference j hj L F GF) =
        (Dp R / (α R : ℂ) - Dp r / (α r : ℂ)) / (q : ℂ) := by
      let c₁ := ((q⁻¹ : ℝ) : ℂ) / (α R : ℂ)
      let c₂ := ((q⁻¹ : ℝ) : ℂ) / (α r : ℂ)
      have hFdef : F = fun ψ => c₁ * W R ψ - c₂ * W r ψ := by
        funext ψ; dsimp only [F, c₁, c₂]; ring
      have hGdef : GF = fun ψ x => c₁ * dW R ψ x - c₂ * dW r ψ x := by
        funext ψ x
        dsimp only [GF, dW, c₁, c₂, nonlinearResponseGrad]
        change _ = _ / (α R : ℂ) * (G R ψ x - (α R : ℂ) * waveCoeff 0 x) -
          _ / (α r : ℂ) * (G r ψ x - (α r : ℂ) * waveCoeff 0 x)
        have hRne : (α R : ℂ) ≠ 0 := by exact_mod_cast hαR₀.ne'
        have hrne : (α r : ℂ) ≠ 0 := by exact_mod_cast hαr₀.ne'
        field_simp
        ring
      have hlin := gradDifference_scaled_sub hD hCons hDom hg j hj L (W R) (W r) (dW R) (dW r)
        c₁ c₂ (hWeakW R hR₀) (hWeakW r hr) (hGradP R hR₀).1 (hGradP r hr).1
      let V₁ := Ch.gradDifference j hj L (W R) (dW R)
      let V₂ := Ch.gradDifference j hj L (W r) (dW r)
      have hh := l2InnerField_lincomb (μ := μj) hf.2.2.1.2.1
        (gradDifference_rows hD hCons hg j hj L _ _ (hWeakW R hR₀).2.1 (hGradP R hR₀).2)
        (gradDifference_rows hD hCons hg j hj L _ _ (hWeakW r hr).2.1 (hGradP r hr).2) c₁ (-c₂)
      change l2InnerField μj v (fun ψ y => c₁ * V₁ ψ y + (-c₂) * V₂ ψ y) =
        c₁ * Dp R + (-c₂) * Dp r at hh
      change Ch.gradDifference j hj L (fun ψ => c₁ * W R ψ - c₂ * W r ψ)
        (fun ψ x => c₁ * dW R ψ x - c₂ * dW r ψ x) =
        (fun ψ y => c₁ * V₁ ψ y - c₂ * V₂ ψ y) at hlin
      have heq : Ch.gradDifference j hj L F GF = (fun ψ y => c₁ * V₁ ψ y - c₂ * V₂ ψ y) :=
        (congrArg₂ (Ch.gradDifference j hj L) hFdef hGdef).trans hlin
      simp only [neg_mul, ← sub_eq_add_neg] at hh
      refine (congrArg (l2InnerField μj v) heq).trans (hh.trans ?_)
      simp only [c₁, c₂, Complex.ofReal_inv]
      ring
    have hPair : l2Inner μj z (fun ψ => u ψ - w ψ) =
        Mean / ((α R : ℂ) * (q : ℂ) * (R : ℂ)) - ((L / α r * t / q : ℝ) : ℂ) * Source := by
      simp only [u, w, div_eq_mul_inv, sub_eq_add_neg, mul_comm (P _), ← neg_mul]
      rw [scalar_pairing_lincomb hz.2.1 hP hf₀.2.2.1.1]
      dsimp only [Mean, Source]
      ring
    have htC : (t : ℂ) / (ℓ : ℂ) = (R : ℂ)⁻¹ := by
      exact_mod_cast (show t / ℓ = R⁻¹ by rw [ht_eq]; field_simp)
    have hIdentity := normalized_test_identity (q := (q : ℂ))
      (by exact_mod_cast hℓ.ne') (by exact_mod_cast hαR₀.ne') (by exact_mod_cast hαr₀.ne')
      (by exact_mod_cast hq.ne') (by exact_mod_cast hR₀.ne') htC hmain hold hsrc
    have hOldN : ‖Old‖ ≤ Ct * (Cu * ρ) * q * r := by
      have hwLp : MemLp wGen 2 μj := hwGen.2.1
      have hh := scalar_pairing_neg_left (μ := μj) hwLp hP'
      change Old = -l2Inner μj wGen P' at hh
      rw [hh, norm_neg]
      have hwNorm' : Real.sqrt (sqNorm μj wGen).toReal ≤ Ct := hwNorm
      exact (cubic_l2Inner_bound hwLp hP').trans
        ((mul_le_mul hwNorm' hP'bd (Real.sqrt_nonneg _) hCt.le).trans_eq (by ring))
    have hAvgN : t * ‖Avg‖ ≤ Ct * (Ca * Cu * ρ * rate) * q := by
      have hvLp (x : TorusSite (D.levSide M j)) : MemLp (fun ψ => v ψ x) 2 μj := hf.2.2.1.2.1 x
      have hh : ‖Avg‖ ≤ Real.sqrt (sqNormField μj v).toReal * ((Ca * Cu * ρ) * rate * q) :=
        (norm_l2InnerField_le hvLp hMavg).trans
          (mul_le_mul_of_nonneg_left hAvgbd (Real.sqrt_nonneg _))
      calc
        _ ≤ t * (Real.sqrt (sqNormField μj v).toReal * ((Ca * Cu * ρ) * rate * q)) :=
          mul_le_mul_of_nonneg_left hh ht.le
        _ = (t * Real.sqrt (sqNormField μj v).toReal) * ((Ca * Cu * ρ) * rate * q) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hvNorm (by positivity)).trans_eq (by ring)
    have hPredN : t * ‖Pred‖ ≤ Ct * (Cp * B * ρ * ℓ ^ 2 / (t * D.ell M ^ 2)) * q := by
      have hfLp' : MemLp f 2 μj := hfLp
      have hpair := cubic_l2Inner_bound hfLp' (exports_memLp_perpPart hY hXf)
      have hper := pairing_perpPart (μ := μj) hY hXf hfLp' hf.2.1.2.2.2
      have hpair' : ‖Pred‖ ≤ Real.sqrt (sqNorm μj f).toReal *
          Real.sqrt (sqNorm μj (perpPart μj Y Xforce)).toReal :=
        (congrArg norm hper.symm).le.trans hpair
      have hXPb : Real.sqrt (sqNorm μj (perpPart μj Y Xforce)).toReal ≤
          Cp * B * ℓ ^ 2 * (ρ * q) / D.ell M ^ 2 :=
        hXfProj.trans (by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCoup j hi hj) (by positivity)) (by positivity))
      have htnorm : t * Real.sqrt (sqNorm μj f).toReal ≤ Ct / t := by
        rw [le_div_iff₀ ht, mul_right_comm, ← pow_two, Real.sq_sqrt hσ.le]
        exact hfNorm
      calc
        _ ≤ t * (Real.sqrt (sqNorm μj f).toReal * (Cp * B * ℓ ^ 2 * (ρ * q) / D.ell M ^ 2)) :=
          mul_le_mul_of_nonneg_left (hpair'.trans
            (mul_le_mul_of_nonneg_left hXPb (Real.sqrt_nonneg _))) ht.le
        _ = (t * Real.sqrt (sqNorm μj f).toReal) * (Cp * B * ℓ ^ 2 * (ρ * q) / D.ell M ^ 2) := by ring
        _ ≤ (Ct / t) * (Cp * B * ℓ ^ 2 * (ρ * q) / D.ell M ^ 2) :=
          mul_le_mul_of_nonneg_right htnorm (by positivity)
        _ = _ := by ring
    rw [hPair, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div, hIdentity, ← hcp]
    exact test_error_bound hL₀.le ht hαR hαr hq hR₀ (hDpair z f v hzreal hz hzn hf) hOldN hAvgN hPredN
  have hn := norm_le_of_real_tests hErr (by positivity) hCoeff
  refine hn.trans ?_
  have hrR : 0 ≤ r / R := by positivity
  have hrate : 0 ≤ rate := Real.rpow_nonneg hb₀.le _
  have hgeom : 0 ≤ ℓ ^ 2 / (t * D.ell M ^ 2) := by positivity
  have hC₀ : 2 * Ct * ρ * Cu ≤ C := by
    dsimp only [C]
    have h := mul_le_mul_of_nonneg_left (show Cu ≤ Cu + Ca * Cu + Cp * B by
      linarith only [mul_nonneg hCa.le hCu.le, mul_nonneg hCp.le hB.le])
      (show 0 ≤ 2 * Ct * ρ by positivity)
    linarith only [h]
  have hC₁ : 2 * Ct * ρ * (Ca * Cu) ≤ C := by
    dsimp only [C]
    have h := mul_le_mul_of_nonneg_left (show Ca * Cu ≤ Cu + Ca * Cu + Cp * B by
      linarith only [hCu.le, mul_nonneg hCp.le hB.le]) (show 0 ≤ 2 * Ct * ρ by positivity)
    linarith only [h]
  have hC₂ : 2 * Ct * ρ * (Cp * B) ≤ C := by
    dsimp only [C]
    have h := mul_le_mul_of_nonneg_left (show Cp * B ≤ Cu + Ca * Cu + Cp * B by
      linarith only [hCu.le, mul_nonneg hCa.le hCu.le]) (show 0 ≤ 2 * Ct * ρ by positivity)
    linarith only [h]
  have hCadd : C ≤ C * (1 + L) :=
    le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hL₀.le)
  have hr₀ := mul_le_mul_of_nonneg_right (hC₀.trans hCadd) hrR
  have hCL : C * L ≤ C * (1 + L) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le
  have hr₁ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hC₁ hL₀.le).trans hCL) hrate
  have hr₂ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hC₂ hL₀.le).trans hCL) hgeom
  calc
    _ = 2 * γ + (2 * Ct * ρ * Cu * (r / R) + 2 * Ct * ρ * (Ca * Cu) * L * rate +
        2 * Ct * ρ * (Cp * B) * L * (ℓ ^ 2 / (t * D.ell M ^ 2))) := by ring
    _ ≤ 2 * γ + (C * (1 + L) * (r / R) + C * (1 + L) * rate +
        C * (1 + L) * (ℓ ^ 2 / (t * D.ell M ^ 2))) :=
      add_le_add le_rfl (add_le_add (add_le_add hr₀ hr₁) hr₂)
    _ = _ := by ring

end Phi44.Proofs.Ratio
