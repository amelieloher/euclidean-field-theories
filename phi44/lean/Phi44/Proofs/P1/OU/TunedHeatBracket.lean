module

public import Phi44.Proofs.P1.OU.SampledHeatBand
public import Phi44.Proofs.P1.OU.SampledBracketLimits
import Phi44.Proofs.P1.OU.UniformBracketProfile
import Phi44.Proofs.P1.OU.RealBracketComparison
import Phi44.Proofs.P1.DynExist.Moments
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.Analytic.Momentum
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniform concentration along sampled heat pieces

The bracket of a sampled backward heat piece has the deterministic
limit of lines 4989–4997, uniformly on the closed observation slab.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Phi44.Proofs

private theorem ou_tuned_heat_even : TunedSetup.Eventually (fun D => Even D.Q) := by
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ =>
    Eventually.of_forall fun _ _ _ h => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  exact h.2.2.1

/-- The spatial squared L² norm is continuous on real Schwartz tests. -/
public theorem ou_schwartz_energy_continuous :
    Continuous (fun h : SchwartzTestFn => ∫ y, h y ^ 2) := by
  have he (h : SchwartzTestFn) : ‖h.toLp 2 volume‖ ^ 2 = ∫ y, h y ^ 2 := by
    rw [SchwartzMap.toLp, Lp.norm_toLp, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp_rw [← he]
  exact ((SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Space)).continuous.norm).pow 2

/-- Under the same hypotheses as the fixed-test bracket limit, it
holds uniformly in each piece of the sampled backward heat profile. -/
public theorem ou_tuned_heat_bracket_limit
    (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt) (hAll : ResponseAllMomenta.Stmt)
    (hComp : ResponseComparison.Stmt) (hFlow : CriticalFlow.Stmt)
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (hPoisson : TorusPoissonSummation.Stmt) (hTori : TunedTori.Stmt)
    (hLocal : CorrectorLocalApproximation.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ [IsProbabilityMeasure (criticalLaw g)],
      IsTranslationInvariant (criticalLaw g) → IsMixing (criticalLaw g) →
      ∀ (η ν : ℝ), 0 < η → 0 < ν → dynInverseMobility φ P = η⁻¹ →
        (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
          |symbolAtInfinity φ P p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) →
      ∀ (a : ℝ), 0 < a → ∀ (K : ℕ) (t : ℕ → ℝ), Monotone t →
      ∀ (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn),
      (∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ a⁻¹) →
      (∀ k, Continuous (v k)) →
      (∀ k s q, ouAngularFourier (v k s) q =
        ouHeatPiece t K (η * ν * euclidNorm q ^ 2) (fun j => ouAngularFourier (f j) q) k s) →
      ∀ (m : ℝ → ℕ), (∀ᶠ R in atTop, a * R ∈ Icc (D.ell (m R)) (D.ell (m R + 1))) →
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ k (ε : ℝ), 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ M in atTop,
        ∀ s ∈ Icc (t k) (t (k + 1)),
        let F := ouScaledSlowGrad (T.gibbs M) (ouSampledCoeff (v k s) R) R
          (fun j => Z M j (a * R)) (fun j => G M j (a * R))
        (∫ ψ, |(∑ x, (F ψ x).re ^ 2) - η * ∫ y, v k s y ^ 2| ∂T.gibbs M) < ε := by
  have hFixed := ou_tuned_real_sampled_bracket_concentration
    hInf hMob hAll hComp hFlow hEx hId hBridge hH hPoisson hTori hLocal
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b
      (MobilityAux.tunedEventually_and ou_tuned_heat_even
        (MobilityAux.tunedEventually_and hComp hFixed)))
  intro D ⟨hb, hEven, ⟨_, _, hComp⟩, hFixed⟩
  filter_upwards [hComp, hFixed, self_mem_nhdsWithin] with g hComp hFixed hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ _ hShift hMix η ν hη hν hInv hStiff a ha
    K t ht f v hSupport hvC hv m hm A Z G hResp k
  let μ := T.gibbs
  let _ (M : ℕ) : IsProbabilityMeasure (μ M) := DynExist.isProbabilityMeasure_torusGibbs _ _ _ hg₀
  let F (R : ℝ) (M : ℕ) (s : ℝ) := ouScaledSlowGrad (μ M) (ouSampledCoeff (v k s) R) R
    (fun j => Z M j (a * R)) (fun j => G M j (a * R))
  let B (R : ℝ) (M : ℕ) (s : ℝ) (ψ : TorusField (D.side M)) := ∑ x, (F R M s ψ x).re ^ 2
  let E (s : ℝ) := η * ∫ y, v k s y ^ 2
  have hEc : Continuous E := (ou_schwartz_energy_continuous.comp (hvC k)).const_mul _
  have hRlarge : ∀ᶠ R : ℝ in atTop, max 0 (a⁻¹ / Real.pi) < R := eventually_gt_atTop _
  have hInt : ∀ᶠ R : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ s ∈ Icc (t k) (t (k + 1)), Integrable (B R M s) (μ M) := by
    filter_upwards [hRlarge] with R hR
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM s _
    have hs : 0 < a * R := mul_pos ha ((le_max_left _ _).trans_lt hR)
    apply integrable_finsetSum
    intro x _
    have hf := ou_scaled_slow_grad_memLp (μ M) (ouSampledCoeff (v k s) R) R
      (fun j => Z M j (a * R)) (fun j => G M j (a * R))
      (fun j x => (hResp M hM j _ hs).2.1.2.1 x) x
    have hh := Complex.reCLM.comp_memLp' hf
    exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  let H := (K : ℝ) * ∑ j ∈ Finset.range K, ((∫ x, f j x ^ 2) + 1)
  have hH₀ : 0 ≤ H := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun j _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one)
  let dmax := η * ν * (a⁻¹) ^ 2
  have hdmax : 0 ≤ dmax := by dsimp [dmax]; positivity
  have hLip : ∀ᶠ R : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ s ∈ Icc (t k) (t (k + 1)), ∀ u ∈ Icc (t k) (t (k + 1)),
        (∫ ψ, |B R M s ψ - B R M u ψ| ∂μ M) ≤ (2 * dmax * H) * |s - u| := by
    filter_upwards [hRlarge] with R hR
    have hR₀ := (le_max_left _ _).trans_lt hR
    have hBand : a⁻¹ < Real.pi * R := by
      exact ((div_lt_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans_lt hR)).trans_eq (mul_comm _ _)
    have hSide := tendsto_natCast_atTop_iff.mp (tendsto_tunedSide_atTop D (by omega))
    have hB := ou_sampled_heat_base_budget f K hR₀ hBand hSupport hSide
      (fun M => by change Even (D.Q * D.b ^ (M - 0)); exact hEven.mul_right _)
    filter_upwards [hB, eventually_ge_atTop (1 : ℕ)] with M hB hM s hs u hu
    let d (i : TorusSite (D.side M)) := min (η * ν * (R * euclidNorm (torusMomentumBZ i)) ^ 2) dmax
    have hD (i : TorusSite (D.side M)) : d i ∈ Icc 0 dmax :=
      ⟨le_min (by positivity) hdmax, min_le_right _ _⟩
    let c := fun j => ouSampledCoeff (L := D.side M) (f j) R
    have he (w : ℝ) : ouSampledCoeff (L := D.side M) (v k w) R =
        fun i => ouHeatPiece t K (d i) (fun j => c j i) k w :=
      funext fun i => ou_sampled_heat_piece_bounded_rate t K (mul_nonneg hη.le hν.le)
        f v hSupport hv hR₀ k w i
    have hR' : 0 < a * R := mul_pos ha hR₀
    have hα (j : TorusSite (D.side M)) :
        1 ≤ responseCoeff (μ M) (wave j) (Z M j (a * R)) :=
      (hComp T M hM j (A M j) (Z M j) (G M j) (hResp M hM j) _ _ hR' le_rfl).2.2.2.2.2.1
    have hh := ou_heat_piece_real_bracket_modulus hEx hId hBridge hH (T.lam M) g R hg₀ hR'
      (A M) (Z M) (G M) (hResp M hM) hα K t ht d hdmax (Real.sqrt_nonneg H) hD c
      (hB.trans_eq (Real.sq_sqrt hH₀).symm) k hs.2 hu.2
    dsimp only at hh
    rw [Real.sq_sqrt hH₀] at hh
    simpa only [B, F, μ, TunedFlow.gibbs, he s, he u] using hh
  have hLim (s : ℝ) (_ : s ∈ Icc (t k) (t (k + 1))) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ R : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
        (∫ ψ, |B R M s ψ - E s| ∂μ M) < ε := by
    have hsup (q : Fin 4 → ℝ) (hq : ouAngularFourier (v k s) q ≠ 0) : euclidNorm q ≤ a⁻¹ :=
      ou_backward_heat_piece_support t K (η * ν) f v {p | euclidNorm p ≤ a⁻¹}
        hSupport hv k s q hq
    have hh := hFixed T Ω P ξ φ hφ hShift hMix η ν hη hν hInv hStiff a ha (v k s) hsup ε hε
    filter_upwards [hh, hm] with R hR hm
    exact hR (m R) hm A Z G hResp
  exact ou_uniform_real_bracket_profile μ B E hEc.continuousOn hInt
    (mul_nonneg (mul_nonneg (by norm_num) hdmax) hH₀) hLip hLim

end Phi44.Proofs
