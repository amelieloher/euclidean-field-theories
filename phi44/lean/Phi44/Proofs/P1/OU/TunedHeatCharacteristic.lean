module

public import Phi44.Proofs.P1.OU.SampledHeatIto
public import Phi44.Proofs.P1.OU.TunedHeatDrift
public import Phi44.Proofs.P1.OU.TunedHeatBracket
import Phi44.Proofs.P1.OU.TunedAnnularVariance
import Phi44.Proofs.P1.OU.SampledHeatInitialBounds
import Phi44.Proofs.P1.OU.SampledHeatBudgetAll
import Phi44.Proofs.P1.OU.ResponseWitnesses
import Phi44.Proofs.P1.DynExist.Moments
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Gaussian characteristic estimate for sampled tuned-torus tests

The drift, bracket and observation errors vanish in the
volume-then-scale limit. The only remaining term at fixed initial
time is bounded by the exponential of its gap to the first observation.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal ContDiff

namespace Phi44.Proofs

private theorem ou_tuned_heat_char_even : TunedSetup.Eventually (fun D => Even D.Q) := by
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ =>
    Eventually.of_forall fun _ _ _ h => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  exact h.2.2.1

/-- At fixed past endpoint, the sampled observation sum has the
characteristic function of the deterministic backward heat bracket,
up to the exponentially small initial term of line 4997. -/
public theorem ou_tuned_sampled_heat_characteristic
    (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt) (hAll : ResponseAllMomenta.Stmt)
    (hComp : ResponseComparison.Stmt) (hFlow : CriticalFlow.Stmt)
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (hPoisson : TorusPoissonSummation.Stmt) (hTori : TunedTori.Stmt)
    (hLocal : CorrectorLocalApproximation.Stmt) (hRev : TorusLangevinStationaryReversible.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ [IsProbabilityMeasure (criticalLaw g)],
      IsTranslationInvariant (criticalLaw g) → IsMixing (criticalLaw g) →
      ∀ (η ν : ℝ), 0 < η → 0 < ν → dynInverseMobility φ P = η⁻¹ →
        (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
          |symbolAtInfinity φ P p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) →
      ∀ (a : ℝ), 0 < a → ∀ (K : ℕ) (t : ℕ → ℝ≥0), Monotone t →
      ∀ (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn),
      (∀ j ∈ range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹) →
      (∀ k, Continuous (v k)) →
      (∀ k s q, ouAngularFourier (v k s) q =
        ouHeatPiece (fun j => (t j : ℝ)) K (η * ν * euclidNorm q ^ 2)
          (fun j => ouAngularFourier (f j) q) k s) →
      ∀ (m : ℝ → ℕ), (∀ᶠ R in atTop, a * R ∈ Icc (D.ell (m R)) (D.ell (m R + 1))) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ᶠ M in atTop,
        ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (ξ' : (ℝ × TorusSite (D.side M) → ℝ) → Ω' → ℝ) (ψ : ℝ → Ω' → TorusField (D.side M)),
          IsTorusLangevinSolution (D.side M) (T.lam M) g (T.gibbs M) ξ' ψ P' →
        let Y := fun w => (∑ k ∈ range K, ∑ j, ouSampledCoeff (f k) R j *
          wave j (ψ (R ^ 2 * t (k + 1)) w)).re
        let V := 2 * ∑ k ∈ range K, ∫ s in (t k : ℝ)..(t (k + 1) : ℝ), η * ∫ z, v k s z ^ 2
        let B := Real.sqrt ((ν / 2 * a ^ 2)⁻¹)
        let Q := Real.sqrt ((K : ℝ) * ∑ j ∈ range K, ((∫ z, f j z ^ 2) + 1))
        ‖(∫ w, Complex.exp ((Y w : ℂ) * Complex.I) ∂P') - (Real.exp (-V / 2) : ℂ)‖ ≤
          ε + B * (Real.exp (-(η * ν * a ^ 2) * ((t 1 : ℝ) - t 0)) * Q) := by
  have hb := ou_tuned_heat_bracket_limit hInf hMob hAll hComp hFlow hEx hId hBridge hH hPoisson hTori hLocal
  have hd := ou_tuned_heat_drift_limit hInf hMob hAll hComp hFlow hEx
  have hw := ou_tuned_slow_response_limit hAll hComp hFlow hEx
  have hvar := ou_tuned_annular_inverse_variance hInf
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b
      (MobilityAux.tunedEventually_and ou_tuned_heat_char_even
        (MobilityAux.tunedEventually_and hb (MobilityAux.tunedEventually_and hd
          (MobilityAux.tunedEventually_and hw hvar)))))
  intro D ⟨hb, hEven, hB, hD, hW, hVar⟩
  filter_upwards [hB, hD, hW, hVar, self_mem_nhdsWithin] with g hB hD hW hVar hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ _ hShift hMix η ν hη hν hInv hStiff a ha K t ht f v hsup hvC hv m hm ε hε
  let τ := fun k => (t k : ℝ)
  have ht' : Monotone τ := fun _ _ hij => NNReal.coe_le_coe.mpr (ht hij)
  let E := fun k s => η * ∫ z, v k s z ^ 2
  have hE (k : ℕ) : Continuous (E k) := (ou_schwartz_energy_continuous.comp (hvC k)).const_mul _
  have hE₀ (k : ℕ) (s : ℝ) : 0 ≤ E k s := mul_nonneg hη.le (integral_nonneg fun _ => sq_nonneg _)
  let V := 2 * ∑ k ∈ range K, ∫ s in τ k..τ (k + 1), E k s
  have hV : 0 ≤ V := mul_nonneg (by norm_num)
    (sum_nonneg fun k _ => intervalIntegral.integral_nonneg (ht' (Nat.le_succ k)) (fun s _ => hE₀ k s))
  let C := 2 + Real.exp ((V + 1) / 2) / 2 * (2 * V + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := ε / (1 + K + (τ K - τ 0) + C * (2 * (τ K - τ 0)))
  have ht₀ := sub_nonneg.mpr (ht' (Nat.zero_le K))
  have hDen : 0 < 1 + K + (τ K - τ 0) + C * (2 * (τ K - τ 0)) := by positivity
  have hδ : 0 < δ := div_pos hε hDen
  have hδeq : (K : ℝ) * δ + (δ + (τ K - τ 0) * δ + C * (2 * ((τ K - τ 0) * δ))) = ε := by
    rw [show (K : ℝ) * δ + (δ + (τ K - τ 0) * δ + C * (2 * ((τ K - τ 0) * δ))) =
      δ * (1 + K + (τ K - τ 0) + C * (2 * (τ K - τ 0))) by ring]
    exact div_mul_cancel₀ _ hDen.ne'
  choose A Z G hResp using fun M => ou_response_families (L := D.side M) hEx (T.lam M) g hg₀
  have hFam M (_ : 1 ≤ M) := hResp M
  let Qsq := (K : ℝ) * ∑ j ∈ range K, ((∫ z, f j z ^ 2) + 1)
  have hQsq : 0 ≤ Qsq := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun j _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one)
  let Q := Real.sqrt Qsq
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  let B := Real.sqrt ((ν / 2 * a ^ 2)⁻¹)
  have hB₀ : 0 ≤ B := Real.sqrt_nonneg _
  have hUpper j hj q hq := (hsup j hj q hq).2
  have hBf (k : ℕ) (hk : k ∈ range K) := hB T Ω P ξ φ hφ hShift hMix η ν hη hν hInv hStiff
    a ha K τ ht' f v hUpper hvC hv m hm A Z G hFam k δ hδ
  have hBj := (eventually_all_finset (range K)).mpr hBf
  have hD' := hD T Ω P ξ φ hφ η ν hη hν hInv hStiff a ha K τ ht' f hsup m hm A Z G hFam δ hδ
  have hW' := hW T a Q ha hQ δ hδ
  have hVar' := hVar T Ω P ξ φ hφ ν hν hStiff a ha
  filter_upwards [hBj, hD', hW', hVar', hm, eventually_gt_atTop (max 0 (a⁻¹ / Real.pi))]
    with R hBj hD hW hVar hm hR
  have hR₀ := (le_max_left _ _).trans_lt hR
  have hBand : a⁻¹ < Real.pi * R := by
    exact ((div_lt_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans_lt hR)).trans_eq (mul_comm _ _)
  have hr : 0 < a * R := mul_pos ha hR₀
  have hSide := tendsto_natCast_atTop_iff.mp (tendsto_tunedSide_atTop D (by omega))
  have hBud := ou_sampled_heat_budget_all f K hR₀ hBand hUpper hSide
    (fun M => by change Even (D.Q * D.b ^ (M - 0)); exact hEven.mul_right _) τ ht'
  filter_upwards [(eventually_all_finset (range K)).mpr hBj, hD, hW (m R) hm A Z G hFam,
    hVar, hBud, eventually_ge_atTop (1 : ℕ)] with M hBj hD hW hVar hBud hM
  intro Ω' _ P' _ ξ' ψ hψ Y V' B' Q'
  let μ := T.gibbs M
  let _ : IsProbabilityMeasure μ := DynExist.isProbabilityMeasure_torusGibbs _ _ _ hg₀
  let z := fun j => Z M j (a * R)
  let w := fun j => G M j (a * R)
  let c := fun j => ouSampledCoeff (L := D.side M) (f j) R
  let d := fun j : TorusSite (D.side M) => η * ν * (R * euclidNorm (torusMomentumBZ j)) ^ 2
  obtain ⟨F, hF, hFZ, hGrad, hGen⟩ := ou_normalized_slow_representatives hEx hId (T.lam M) g hg₀
    (a * R) hr (A M) (Z M) (G M) (hResp M)
  have hZ (j : TorusSite (D.side M)) : MemLp (z j) 2 μ ∧ MemLp (wave j) 2 μ :=
    ⟨(hResp M j _ hr).2.1.1, (hEx _ (T.lam M) g hg₀ j).1⟩
  have hG (j i : TorusSite (D.side M)) : MemLp (fun p => w j p i) 2 μ :=
    (hResp M j _ hr).2.1.2.1 i
  have hObs (k : ℕ) (hk : k ∈ range K) := hW Finset.univ (c k)
    ((hBud.1 k hk).trans_eq (Real.sq_sqrt hQsq).symm)
  have hDrift := hD F hF hFZ hGen
  have hBracket (k : ℕ) (hk : k ∈ range K) (s : ℝ) (hs : s ∈ Icc (τ k) (τ (k + 1))) :
      let W := ouScaledSlowGrad μ (fun j => ouHeatPiece τ K (d j) (fun l => c l j) k s) R z w
      (∫ p, |(∑ x, (W p x).re ^ 2) - E k s| ∂μ) ≤ δ := by
    have hh := (hBj k hk s hs).le
    have he : ouSampledCoeff (L := D.side M) (v k s) R =
        fun j => ouHeatPiece τ K (d j) (fun l => c l j) k s :=
      funext fun j => ou_sampled_heat_piece_coeff τ K (η * ν) f v hv hR₀ k s j
    rw [he] at hh
    exact hh
  classical
  let J := (Finset.univ : Finset (TorusSite (D.side M))).filter fun j =>
    torusMomentumBZ j ∈ brillouinZone ∧ euclidNorm (torusMomentumBZ j) ∈ Icc (a / R) (a * R)⁻¹
  have hJ (j : TorusSite (D.side M)) (hj : j ∈ J) := (mem_filter.mp hj).2
  have hRate (j : TorusSite (D.side M)) (hj : j ∈ J) : η * ν * a ^ 2 ≤ d j := by
    have h := (div_le_iff₀ hR₀).mp (hJ j hj).2.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (by simpa only [mul_comm] using h) 2)
      (mul_nonneg hη.le hν.le)
  have hZero (j : TorusSite (D.side M)) (hj : j ∉ J) :
      ouHeatPiece τ K (d j) (fun l => c l j) 0 (τ 0) = 0 :=
    ou_sampled_heat_zero_off_annulus f K τ d hR₀ hsup j (fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)) 0 (τ 0)
  have hVar'' (j : TorusSite (D.side M)) (hj : j ∈ J) :
      (sqNorm μ (wave j)).toReal ≤ B ^ 2 * R ^ 2 :=
    ou_annular_variance_bound ENNReal.toReal_nonneg hν ha hR₀ (hJ j hj).2.1
      (hVar j (hJ j hj).1 (hJ j hj).2)
  have hShift' (j : TorusSite (D.side M)) : μ.map (torusShiftField j) = μ := by
    have he : torusShiftField j = fun (φ : TorusField (D.side M)) i => φ (i + -j) := by
      funext φ i
      exact congrArg φ (sub_eq_add_neg _ _)
    rw [he]
    exact (measurePreserving_torusGibbs_shift (T.lam M) g (-j)).map_eq
  have hIniBud (s : ℝ) (hs : s ≤ τ 1) :
      R ^ 2 * ∑ j ∈ J, ‖ouHeatPiece τ K (d j) (fun l => c l j) 0 s‖ ^ 2 ≤ Q ^ 2 :=
    (hBud.2 J d (fun j _ => by dsimp [d]; positivity) 0 s hs).trans_eq (Real.sq_sqrt hQsq).symm
  have hResIni := hW J (fun j => ouHeatPiece τ K (d j) (fun l => c l j) 0 (τ 0))
    (hIniBud (τ 0) (ht' (by decide)))
  have hLaw := (hRev (D.side M) (T.lam M) g hg₀ Ω' P' ξ' ψ hψ).1
    (R ^ 2 * τ 0) (mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))
  have hInitial := ou_sampled_initial_heat_le μ hLaw hShift' R J K τ ht' d c F z
    (fun j _ => hFZ j) (fun j _ => (hZ j).1) (fun j _ => (hZ j).2) hRate hB₀ hVar''
    hQ (hIniBud (τ 1) le_rfl) hZero hResIni
  have hChar := ou_sampled_heat_characteristic hRev hg₀ hψ hR₀ K t ht d c F z w hF E hE hE₀
    δ δ δ (δ + B * (Real.exp (-(η * ν * a ^ 2) * (τ 1 - τ 0)) * Q))
    hFZ hGrad hG hZ hObs (fun k _ s hs => hDrift k s hs.2)
    hBracket hInitial.1 hInitial.2
  refine hChar.trans_eq ?_
  change (K : ℝ) * δ + ((δ + B * (Real.exp (-(η * ν * a ^ 2) * (τ 1 - τ 0)) * Q)) +
    (τ K - τ 0) * δ + C * (2 * ((τ K - τ 0) * δ))) = _
  rw [← hδeq]
  ring

end Phi44.Proofs
