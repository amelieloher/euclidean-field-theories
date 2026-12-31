module

public import Phi44.Proofs.P1.OU.SampledBracket
public import Phi44.Proofs.P1.OU.TunedBracketMean
public import Phi44.Proofs.P1.OU.TunedFoldedCorrector
import Phi44.Proofs.P1.OU.TunedFixedGradient
import Phi44.Proofs.P1.OU.TunedGradientTransfer
import Phi44.Proofs.P1.OU.BracketSmallError
import Phi44.Proofs.P1.OU.CorrectorImaginary
import Phi44.Proofs.P1.OU.SampledCoefficientNorm
import Phi44.Proofs.P1.OU.ResponseWitnesses
import Phi44.Proofs.P1.DynExist.Moments
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Concentration of the real sampled bracket

Take the volume limit at fixed observation and corrector radii.
The errors in lines 4965–4987 give concentration around the true
mobility times the L² energy of the Schwartz test.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Phi44.Proofs

private theorem ou_tuned_q_even : TunedSetup.Eventually (fun D => Even D.Q) := by
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ =>
    Eventually.of_forall fun _ _ _ h => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  exact h.2.2.1

private theorem ou_scaled_gradient_subset {L : ℕ} [NeZero L]
    (μ : Measure (TorusField L)) (c : TorusSite L → ℂ) (R : ℝ)
    (Z Z' : TorusSite L → TorusField L → ℂ) (G G' : TorusSite L → TorusField L → TorusSite L → ℂ)
    (J : Finset (TorusSite L)) (hJ : ∀ j ∉ J, c j = 0) (ψ : TorusField L) (x : TorusSite L) :
    ouScaledSlowGrad μ c R Z G ψ x - ouScaledSlowGrad μ c R Z' G' ψ x =
      (R : ℂ) * ∑ j ∈ J,
        c j * (G j ψ x / (responseCoeff μ (wave j) (Z j) : ℂ) -
          G' j ψ x / (responseCoeff μ (wave j) (Z' j) : ℂ)) := by
  simp only [ouScaledSlowGrad, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine (Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => ?_)).symm.trans ?_
  · simp [hJ j hj]
  · rfl

private theorem ou_folded_imaginary_energy {L : ℕ} [NeZero L]
    (hP : TorusPoissonSummation.Stmt) (h : SchwartzTestFn) {R b : ℝ}
    (hR : 0 < R) (hband : b < Real.pi * R)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ b)
    {μ : Measure (TorusField L)}
    (hShift : ∀ x : TorusSite L, MeasurePreserving (fun (φ : TorusField L) y => φ (y + x)) μ μ)
    (v : TorusField L → ℂ) (hv : MemLp v 2 μ) :
    (∫ ψ, ∑ x, ‖ouFoldedCorrectorGrad h R v ψ x -
      ((ouFoldedCorrectorGrad h R v ψ x).re : ℂ)‖ ^ 2 ∂μ) =
      (R ^ 2 * ∑ j : TorusSite L, ‖ouSampledCoeff h R j‖ ^ 2) * lpNorm (fun ψ => (v ψ).im) 2 μ ^ 2 := by
  let w := fun ψ => v ψ - ((v ψ).re : ℂ)
  have hw : MemLp w 2 μ := hv.sub (Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' hv))
  have hi : MemLp (fun ψ => (v ψ).im) 2 μ := Complex.imCLM.comp_memLp' hv
  have he (ψ : TorusField L) : ‖w ψ‖ = ‖(v ψ).im‖ := by
    have hh : w ψ = ((v ψ).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w]
    rw [hh, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  have hlp : lpNorm w 2 μ = lpNorm (fun ψ => (v ψ).im) 2 μ := by
    simp only [← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hw.aestronglyMeasurable
      hi.aestronglyMeasurable (Eventually.of_forall he))
  simp_rw [ou_folded_corrector_remove_real]
  change (∫ ψ, ∑ x, ‖ouFoldedCorrectorGrad h R w ψ x‖ ^ 2 ∂μ) = _
  rw [← hlp]
  exact ou_sampled_folded_gradient_energy hP h hR hband hSupport hShift w hw

/-- Step 3 for the real bracket of the sampled slow observable on tuned
tori, at a fixed Schwartz test with compact angular Fourier support. -/
public theorem ou_tuned_real_sampled_bracket_concentration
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
      ∀ (a : ℝ), 0 < a → ∀ (h : SchwartzTestFn),
      (∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ a⁻¹) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ m : ℕ, a * R ∈ Icc (D.ell m) (D.ell (m + 1)) →
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ᶠ M in atTop,
      let μ := T.gibbs M
      let F := ouScaledSlowGrad μ (ouSampledCoeff h R) R (fun j => Z M j (a * R)) (fun j => G M j (a * R))
      (∫ ψ, |(∑ x, (F ψ x).re ^ 2) - η * ∫ y, h y ^ 2| ∂μ) < ε := by
  have hMean := ou_tuned_slow_bracket_mean_limit hInf hMob hAll hComp hFlow hEx hId hBridge hH
  have hFixed := ou_tuned_sampled_fixed_gradient_limit hInf hComp hId hPoisson hBridge
  have hTwo := ou_tuned_two_radius_gradient_le hInf hMob hComp hFlow hId hBridge hEx hH
  have hFold := ou_tuned_folded_corrector_concentration hTori hLocal hBridge hEx
  have hImag := ou_tuned_corrector_imaginary_small hLocal
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and ou_tuned_q_even
      (MobilityAux.tunedEventually_and hFlow (MobilityAux.tunedEventually_and hMean
        (MobilityAux.tunedEventually_and hFixed (MobilityAux.tunedEventually_and hTwo
          (MobilityAux.tunedEventually_and hFold hImag)))))))
  intro D ⟨hb, hEven, hFlowD, hMean, hFixed, hTwoD, hFold, hImag⟩
  obtain ⟨_, _, _, _, hFlow⟩ := hFlowD
  obtain ⟨C, hC, hTwo⟩ := hTwoD
  filter_upwards [hFlow, hMean, hFixed, hTwo, hFold, hImag, self_mem_nhdsWithin]
    with g hFlow hMean hFixed hTwo hFold hImag hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ _ hShift hMix η ν hη hν hInv hStiff a hapos h hSupport ε hε
  let H := ∫ y, h y ^ 2
  let Q := Real.sqrt (H + 1)
  have hH₀ : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hQsq : Q ^ 2 = H + 1 := Real.sq_sqrt (by positivity)
  obtain ⟨δ, hδ, hδ₁, hApply⟩ := ou_real_bracket_small_error
    (C := η * Q ^ 2 + 1) (half_pos hε)
  obtain ⟨_, _, _, _, _, hSummable, _, _⟩ := hFlow.2 T
  have hgsmall : Tendsto (fun n => |T.critG n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSummable.tendsto_atTop_zero)
  obtain ⟨n, hn⟩ := (eventually_atTop.mp (hgsmall.eventually_lt_const
    (show 0 < δ / (4 * C * Q ^ 2) by positivity)))
  let r := D.ell n
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast (show 1 ≤ D.b by omega)
  have hℓ : Monotone D.ell := pow_right_mono₀ hb₁
  have hr : 1 ≤ r := one_le_pow₀ hb₁
  have hrr : 0 < r := zero_lt_one.trans_le hr
  have hrI : r ∈ Icc (D.ell n) (D.ell (n + 1)) := ⟨le_rfl, hℓ (Nat.le_succ n)⟩
  have hrate : C * |T.critG n| * Q ^ 2 ≤ δ / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * C * Q ^ 2 by positivity)).mp (hn n le_rfl).le
    linarith only [hh, show |T.critG n| * (4 * C * Q ^ 2) = 4 * (C * |T.critG n| * Q ^ 2) by ring]
  let ζ := Real.sqrt (δ / Q ^ 2)
  have hζ : 0 < ζ := Real.sqrt_pos.mpr (by positivity)
  have hζsq : ζ ^ 2 = δ / Q ^ 2 := Real.sq_sqrt (by positivity)
  have hWit (M : ℕ) := ou_phased_resolvents (L := D.side M) hH (T.lam M) g hg₀ r hrr
  choose v V hv hCorrect using hWit
  have hCnc := hFold T hShift hMix r hr (fun M => v M 0) (fun M => V M 0) hCorrect h δ hδ
  have hIm := hImag T r hr ζ hζ
  have hM := hMean T Ω P ξ φ hφ η hη hInv a Q hapos hQ.le δ hδ
  have hF := hFixed T Ω P ξ φ hφ ν hν hStiff r a⁻¹ Q hrr (inv_pos.mpr hapos) hQ.le (δ / 4) (by positivity)
  filter_upwards [hCnc, hM, hF,
    eventually_gt_atTop (max 1 (max (r / a) (a⁻¹ / Real.pi)))] with R hCnc hM hF hR m hm A Z G hResp
  have hR₀ : 0 < R := zero_lt_one.trans ((le_max_left _ _).trans_lt hR)
  have hRband : a⁻¹ < Real.pi * R := by
    rw [mul_comm]
    exact (div_lt_iff₀ Real.pi_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR)
  let s := a * R
  have hsr : r < s := by
    rw [show s = R * a by exact mul_comm _ _]
    exact (div_lt_iff₀ hapos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR)
  have hnm : n ≤ m := by
    by_contra! hlt
    exact hsr.not_ge (hm.2.trans (hℓ hlt))
  have hT := hTwo T Ω P ξ φ hφ n m hnm r hrI s hm hsr.le A Z G hResp
  have hside := tendsto_tunedSide_atTop D (by omega)
  have hCoeff := ou_sampled_coeff_norm_limit h hR₀ hRband hSupport
    (tendsto_natCast_atTop_iff.mp hside) (fun M => by
      change Even (D.Q * D.b ^ (M - 0))
      exact hEven.mul_right _)
  let B (M : ℕ) := R ^ 2 * ∑ j : TorusSite (D.side M), ‖ouSampledCoeff h R j‖ ^ 2
  change Tendsto B atTop (𝓝 H) at hCoeff
  have hBd : ∀ᶠ M in atTop, B M ≤ Q ^ 2 := by
    exact (hCoeff.eventually_lt_const (show H < Q ^ 2 by rw [hQsq]; linarith)).mono fun _ hm => hm.le
  have hTarget := (hCoeff.const_mul η).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hCnc, hM m hm A Z G hResp, hF A Z G hResp, hT, hIm, hBd, hTarget,
    eventually_ge_atTop (1 : ℕ)] with M hCnc hM hF hT hIm hBd hTarget hM₁
  let μ := T.gibbs M
  let _ : IsProbabilityMeasure μ := DynExist.isProbabilityMeasure_torusGibbs _ _ _ hg₀
  let c := ouSampledCoeff (L := D.side M) h R
  let J := Finset.univ.filter fun j => c j ≠ 0
  have hc0 (j : TorusSite (D.side M)) (hj : j ∉ J) : c j = 0 := by simpa [J] using hj
  have hcJ (j : TorusSite (D.side M)) (hj : j ∈ J) := ou_sampled_coeff_cutoff h hR₀ hSupport (Finset.mem_filter.mp hj).2
  have hJsum : ∑ j ∈ J, ‖c j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by simp [hc0 j hj]
  let U := ouScaledSlowGrad μ c R (fun j => Z M j s) (fun j => G M j s)
  let U' := ouScaledSlowGrad μ c R (fun j => Z M j r) (fun j => G M j r)
  let W := ouFoldedCorrectorGrad h R (fun ψ => v M 0 ψ 0)
  have hU (x : TorusSite (D.side M)) : MemLp (fun ψ => U ψ x) 2 μ :=
    ou_scaled_slow_grad_memLp _ _ _ _ _ (fun j x => (hResp M hM₁ j s (hrr.trans hsr)).2.1.2.1 x) x
  have hU' (x : TorusSite (D.side M)) : MemLp (fun ψ => U' ψ x) 2 μ :=
    ou_scaled_slow_grad_memLp _ _ _ _ _ (fun j x => (hResp M hM₁ j r hrr).2.1.2.1 x) x
  have hvLp : MemLp (fun ψ => v M 0 ψ 0) 2 μ := ((hCorrect M).2.2.1 0).1.1
  have hShiftM := measurePreserving_torusGibbs_shift (L := D.side M) (T.lam M) g
  have hW (x : TorusSite (D.side M)) : MemLp (fun ψ => W ψ x) 2 μ :=
    ou_folded_corrector_grad_memLp h R _ hvLp x (hShiftM x)
  have hUU' : (∫ ψ, ∑ x, ‖U ψ x - U' ψ x‖ ^ 2 ∂μ) ≤ δ / 4 := by
    simp_rw [show ∀ ψ x, U ψ x - U' ψ x = _ from
      ou_scaled_gradient_subset μ c R _ _ _ _ J hc0]
    simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, mul_pow, ← Finset.mul_sum, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hT J c hcJ) (sq_nonneg R)).trans ?_
    rw [hJsum, show ∀ y : ℝ, R ^ 2 * (C * T.critG n * y) = C * T.critG n * (R ^ 2 * y) by intros; ring]
    have hbb : 0 ≤ B M := by positivity
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le) hbb).trans
      ((mul_le_mul_of_nonneg_left hBd (by positivity)).trans hrate)
  have hU'W : (∫ ψ, ∑ x, ‖U' ψ x - W ψ x‖ ^ 2 ∂μ) ≤ δ / 4 :=
    hF h (v M) (V M) (hv M) hSupport hBd
  have hUW : (∫ ψ, ∑ x, ‖U ψ x - W ψ x‖ ^ 2 ∂μ) ≤ δ := by
    exact (ou_gradient_energy_triangle_le U U' W hU hU' hW).trans (by linarith only [hUU', hU'W])
  have hImW : (∫ ψ, ∑ x, ‖W ψ x - ((W ψ x).re : ℂ)‖ ^ 2 ∂μ) ≤ δ := by
    have he : (∫ ψ, ∑ x, ‖W ψ x - ((W ψ x).re : ℂ)‖ ^ 2 ∂μ) =
        B M * lpNorm (fun ψ => (v M 0 ψ 0).im) 2 μ ^ 2 :=
      ou_folded_imaginary_energy hPoisson h hR₀ hRband hSupport hShiftM _ hvLp
    rw [he]
    have hh := pow_le_pow_left₀ lpNorm_nonneg (hIm _ _ (hCorrect M)) 2
    exact (mul_le_mul hBd hh (sq_nonneg _) (sq_nonneg Q)).trans_eq (by
      rw [hζsq]
      field_simp [hQ.ne'])
  have hMeanU : |(∫ ψ, ∑ x, ‖U ψ x‖ ^ 2 ∂μ) - η * B M| ≤ δ := by
    have hh := hM J c hcJ (by rw [hJsum]; exact hBd)
    change |(∫ ψ, ∑ x, ‖(R : ℂ) * ∑ j ∈ J, c j *
      (G M j s ψ x / (responseCoeff μ (wave j) (Z M j s) : ℂ))‖ ^ 2 ∂μ) -
      η * (R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2)| ≤ δ at hh
    have e (ψ : TorusField (D.side M)) (x : TorusSite (D.side M)) :
        (∑ j ∈ J, c j * (G M j s ψ x / (responseCoeff μ (wave j) (Z M j s) : ℂ))) =
          ∑ j, c j * (G M j s ψ x / (responseCoeff μ (wave j) (Z M j s) : ℂ)) :=
      Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by rw [hc0 j hj, zero_mul]
    simp_rw [e, hJsum] at hh
    exact hh
  have hEnergy : (∫ ψ, ∑ x, ‖U ψ x‖ ^ 2 ∂μ) ≤ η * Q ^ 2 + 1 := by
    linarith only [(le_abs_self _).trans hMeanU, hδ₁, mul_le_mul_of_nonneg_left hBd hη.le]
  have hCW : (∫ ψ, |(∑ x, ‖W ψ x‖ ^ 2) - ∫ y, ∑ x, ‖W y x‖ ^ 2 ∂μ| ∂μ) ≤ δ := by
    simpa only [W, ouFoldedCorrectorGrad, norm_mul, mul_pow] using hCnc.le
  have hReal := hApply U W hU hW (η * B M) hEnergy hUW hImW hCW hMeanU
  have hRealI : Integrable (fun ψ => ∑ x, (U ψ x).re ^ 2) μ := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hi := Complex.reCLM.comp_memLp' (hU i)
    simp only [pow_two]
    change Integrable ((fun ψ => (U ψ i).re) * fun ψ => (U ψ i).re) μ
    exact hi.integrable_mul hi
  change (∫ ψ, |(∑ x, (U ψ x).re ^ 2) - η * H| ∂μ) < ε
  have hTri : (∫ ψ, |(∑ x, (U ψ x).re ^ 2) - η * H| ∂μ) ≤
      (∫ ψ, |(∑ x, (U ψ x).re ^ 2) - η * B M| ∂μ) + |η * B M - η * H| := by
    have hi := (hRealI.sub (integrable_const (η * B M))).abs
    have e := integral_add hi (integrable_const (μ := μ) |η * B M - η * H|)
    simp only [Pi.sub_apply, integral_const, smul_eq_mul] at e
    have hu : μ.real univ = 1 := by simp [measureReal_def]
    rw [hu, one_mul] at e
    rw [← e]
    exact integral_mono (hRealI.sub (integrable_const _)).abs (hi.add (integrable_const _)) fun ψ =>
      abs_sub_le _ _ _
  exact hTri.trans_lt ((add_lt_add hReal (by simpa only [Metric.mem_ball, Real.dist_eq] using hTarget)).trans_eq
    (add_halves ε))

end Phi44.Proofs
