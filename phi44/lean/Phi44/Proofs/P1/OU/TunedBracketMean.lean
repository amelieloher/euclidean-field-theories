module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Proofs.P1.OU.SlowBracketMean
import Phi44.Proofs.P1.OU.UniformMomentumLimit
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Mean slow bracket on the tuned tori

The diagonal bracket formula in paper line 4960 reduces the mean
error to the deviation of the mobility and the nonlinear-response
estimate, both uniform over modes below the energy cutoff.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs

/-- After taking the torus volume limit at fixed scale, the mean
bracket is uniformly close to mobility times the coefficient energy. -/
public theorem ou_tuned_slow_bracket_mean_limit
    (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt) (hAll : ResponseAllMomenta.Stmt)
    (hComp : ResponseComparison.Stmt) (hFlow : CriticalFlow.Stmt)
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (η : ℝ), 0 < η → dynInverseMobility φ P = η⁻¹ →
      ∀ (a Q : ℝ), 0 < a → 0 ≤ Q → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∀ m : ℕ, a * R ∈ Icc (D.ell m) (D.ell (m + 1)) →
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ᶠ M in atTop, ∀ (J : Finset (TorusSite (D.side M))) (c : TorusSite (D.side M) → ℂ),
        (∀ j ∈ J, torusMomentumBZ j ∈ brillouinZone ∧
          latticeSymbol (torusMomentumBZ j) ≤ ((a * R) ^ 2)⁻¹) →
        R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 ≤ Q ^ 2 →
        let s := a * R
        let μ := T.gibbs M
        let α := fun j => responseCoeff μ (wave j) (Z M j s)
        |(∫ ψ, ∑ x, ‖(R : ℂ) * ∑ j ∈ J, c j * (G M j s ψ x / (α j : ℂ))‖ ^ 2 ∂μ) -
          η * (R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2)| ≤ ε := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and hInf.1
      (MobilityAux.tunedEventually_and hMob.1 (MobilityAux.tunedEventually_and hAll
        (MobilityAux.tunedEventually_and hComp hFlow)))))
  intro D hData
  obtain ⟨hb, hInf, ⟨Cmob, hCmob, hMob⟩, ⟨Cw, hCw, hAll⟩, ⟨_, _, hComp⟩, _, _, _, _, hFlow⟩ := hData
  filter_upwards [hInf, hMob, hAll, hComp, hFlow, self_mem_nhdsWithin] with g hInf hMob hAll hComp hFlow hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ η hη hInv a Q ha hQ ε hε
  let δ := min 1 (ε / ((η + 1) * (Q ^ 2 + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδε : (η * δ + δ ^ 2) * Q ^ 2 ≤ ε := by
    have hδ₁ : δ ≤ 1 := min_le_left _ _
    have hδ₂ : δ * ((η + 1) * (Q ^ 2 + 1)) ≤ ε := by
      exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    calc
      _ ≤ ((η + 1) * δ) * (Q ^ 2 + 1) := by
        apply mul_le_mul
        · nlinarith only [mul_le_mul_of_nonneg_right hδ₁ hδ.le]
        · linarith
        · positivity
        · positivity
      _ ≤ ε := by convert hδ₂ using 1; ring
  obtain ⟨_, _, _, _, _, hSummable, _, _⟩ := hFlow.2 T
  have hCoupling : Tendsto (fun m => |T.critG m|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSummable.tendsto_atTop_zero)
  let τ := min (δ / (2 * Cmob)) (δ / Cw)
  have hτ : 0 < τ := lt_min (div_pos hδ (by positivity)) (div_pos hδ hCw)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hCoupling.eventually_lt_const hτ)
  have hℓ : Monotone D.ell := pow_right_mono₀ (by exact_mod_cast (show 1 ≤ D.b by omega))
  filter_upwards [eventually_gt_atTop (max 1 (D.ell N / a))] with R hR m hm A Z G hResp
  have hRpos : 0 < R := zero_lt_one.trans ((le_max_left _ _).trans_lt hR)
  let s := a * R
  have hs : 0 < s := mul_pos ha hRpos
  have hlarge : D.ell N < s := by
    have hh := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hR)
    simpa only [s, mul_comm a] using hh
  have hNm : N ≤ m := by
    by_contra! h
    exact hlarge.not_ge (hm.2.trans (hℓ h))
  have hgMob : Cmob * T.critG m ≤ δ / 2 := by
    have hgm := (le_abs_self (T.critG m)).trans ((hN m hNm).le.trans (min_le_left _ _))
    have hh := (le_div_iff₀ (mul_pos (by norm_num) hCmob)).mp hgm
    linarith only [show T.critG m * (2 * Cmob) = Cmob * T.critG m * 2 by ring, hh]
  have hgW : |T.critG m| < δ / Cw := (hN m hNm).trans_le (min_le_right _ _)
  let S := brillouinZone ∩ {p | latticeSymbol p ≤ (s ^ 2)⁻¹}
  have hω : Continuous latticeSymbol := by unfold latticeSymbol; fun_prop
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hω continuous_const)
  let α (M : ℕ) (j : TorusSite (D.side M)) := responseCoeff (T.gibbs M) (wave j) (Z M j s)
  let W (M : ℕ) (j : TorusSite (D.side M)) := nonlinearResponse (T.gibbs M) (wave j) (Z M j s)
  have hI := hInf T Ω P ξ φ hφ
  have hM := (hMob T Ω P ξ φ hφ).2.2
  have hVol := ou_uniform_momentum_limit D.side (tendsto_tunedSide_atTop D (by omega))
    hS inter_subset_left α (alphaSymbol φ P s) (hI.2.2.2.1 s hs).2.1.continuousOn
    (fun p hp j hj => ((hI.1 p hp.1 j hj s hs).2.2 (fun M => A M (j M)) (fun M => Z M (j M))
      (fun M => G M (j M)) (fun M hM => hResp M hM (j M))).1) (half_pos hδ)
  obtain ⟨M₀, hAll⟩ := hAll T m
  have hCoupM := ((T.tendsto_coup m).abs).eventually_lt_const hgW
  filter_upwards [hVol, hCoupM, eventually_ge_atTop (max 1 M₀)] with M hVol hCoupM hMlarge J c hJ hc
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hMlarge
  have hM₀ : M₀ ≤ M := (le_max_right _ _).trans hMlarge
  have hh (j : TorusSite (D.side M)) (hj : j ∈ J) : 1 ≤ α M j ∧ |α M j - η⁻¹| ≤ δ ∧
      0 ≤ (sqNorm (T.gibbs M) (W M j)).toReal ∧
      (sqNorm (T.gibbs M) (W M j)).toReal ≤ (δ * s) ^ 2 := by
    have hcomp := hComp T M hM₁ j (A M j) (Z M j) (G M j) (hResp M hM₁ j) s s hs le_rfl
    have hWall := hAll M hM₀ hM₁ j (A M j) (Z M j) (G M j) (hResp M hM₁ j) s hm
    have hsq : (Cw * T.coup M m * s) ^ 2 ≤ (δ * s) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_mul, abs_mul, abs_of_pos hCw, abs_of_pos hs, abs_of_pos (mul_pos hδ hs)]
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using (le_div_iff₀ hCw).mp hCoupM.le) hs.le
    refine ⟨hcomp.2.2.2.2.2.1, ?_, ENNReal.toReal_nonneg, ?_⟩
    · have hlim := (hVol j (hJ j hj)).le
      have hmob := (hM m s hm _ (hJ j hj).2).trans hgMob
      rw [hInv, abs_sub_comm] at hmob
      exact (abs_sub_le (α M j) (alphaSymbol φ P s (torusMomentumBZ j)) η⁻¹).trans
        ((add_le_add hlim hmob).trans_eq (add_halves δ))
    · rw [← ENNReal.toReal_ofReal (sq_nonneg (δ * s))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hWall.trans (ENNReal.ofReal_le_ofReal hsq))
  dsimp only
  change |(∫ ψ, ∑ x, ‖(R : ℂ) * ∑ j ∈ J, c j * (G M j s ψ x / (α M j : ℂ))‖ ^ 2 ∂T.gibbs M) -
    η * (R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2)| ≤ ε
  simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hRpos.le, ← Finset.mul_sum,
    integral_const_mul]
  have hEq : (∫ ψ, ∑ x, ‖∑ j ∈ J, c j * (G M j s ψ x / (α M j : ℂ))‖ ^ 2 ∂T.gibbs M) =
      ∑ j ∈ J, ‖c j‖ ^ 2 * ((α M j)⁻¹ -
        (s ^ 2)⁻¹ * (sqNorm (T.gibbs M) (W M j)).toReal / (α M j) ^ 2) :=
    ou_slow_bracket_mean_eq hEx hId hBridge hH (T.lam M) g hg₀ hs J c (A M) (Z M) (G M)
      (fun j _ => hResp M hM₁ j) (fun j hj => (hh j hj).1)
  rw [hEq]
  rw [show ∀ x y : ℝ, R ^ 2 * x - η * (R ^ 2 * y) = R ^ 2 * (x - η * y) by intros; ring,
    abs_mul, abs_of_nonneg (sq_nonneg R)]
  have he := ou_slow_bracket_mean_error J c (α M) (fun j => (sqNorm (T.gibbs M) (W M j)).toReal)
    hη hs hh
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg R)).trans
    ((by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc (by positivity) :
      R ^ 2 * ((η * δ + δ ^ 2) * ∑ j ∈ J, ‖c j‖ ^ 2) ≤ (η * δ + δ ^ 2) * Q ^ 2).trans hδε)

end Phi44.Proofs
