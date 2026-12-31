module

public import Phi44.Proofs.P1.OU.TunedTorusGaussian
public import Phi44.Proofs.P1.OU.TunedSampledMarginals
public import Phi44.Statements.P1b.MobilityLimit
public import Phi44.Statements.S1011.Covariance
import Phi44.Proofs.P1.OU.SpectralStiffness
import Phi44.Proofs.P1.DynExist.CoreTori
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Annular characteristic convergence for the critical lattice process

Choose the tuned setup before the coupling. At this setup, a fixed-scale
volume limit transfers the stationary torus estimates to the critical
process. The spectral variance identifies the continuum law.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

open DynExist

private theorem ou_small_eventually {A : ℝ → Prop}
    (h : ∃ d > (0 : ℝ), ∀ g ∈ Ioo 0 d, A g) : ∀ᶠ g : ℝ in 𝓝[>] 0, A g := by
  obtain ⟨d, hd, hA⟩ := h
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d, hd, hA⟩

private theorem ou_pick_tuned_setup {A : TunedSetup → Prop}
    (h : TunedSetup.Eventually A) : ∃ D, A D := by
  unfold TunedSetup.Eventually at h
  obtain ⟨k, hk⟩ := h.exists
  obtain ⟨n, hn⟩ := eventually_atTop.mp hk
  let b := 2 * n + 1
  have hb : 0 < b := by dsimp [b]; omega
  have ho : Odd b := ⟨n, rfl⟩
  obtain ⟨θ, hθ, hθA⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ)
    (hn b (by dsimp [b]; omega) hb ho)).exists
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  let Q := 2 * q
  have hq1 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hQ : 0 < Q := by
    have : 0 < q := by exact_mod_cast ((zero_lt_one : (0 : ℝ) < 1).trans hq1)
    dsimp [Q]
    omega
  have hsq : (q : ℝ) ≤ (Q : ℝ) ^ 2 := by
    push_cast [Q]
    nlinarith
  have hr : IsDepthRatio b θ Q :=
    ⟨hθ, hQ, ⟨q, two_mul q⟩, ((le_max_right _ _).trans_lt hq).le.trans hsq⟩
  obtain ⟨C, hC⟩ := (hθA Q hQ hr).exists
  obtain ⟨K, hK⟩ := hC.exists
  exact ⟨⟨k, b, θ, Q, C, K, hb, hQ⟩, hK⟩

private theorem ou_inverse_mobility_from_zero
    {g : ℝ} {Ω : Type} [MeasurableSpace Ω] {φ : ℝ → Ω → Field} {P : Measure Ω}
    (hZero : symbolAtInfinity φ P 0 = 0)
    (hLimit : Tendsto (fun R : ℝ => (R : ℂ) ^ 2 * dynSymbol φ P R 0)
      atTop (𝓝 ((criticalMobility g)⁻¹ : ℂ)))
    (hDyn : Tendsto (fun R : ℝ => alphaSymbol φ P R 0) atTop (𝓝 (dynInverseMobility φ P))) :
    dynInverseMobility φ P = (criticalMobility g)⁻¹ := by
  apply tendsto_nhds_unique hDyn
  have h := (Complex.continuous_re.tendsto ((criticalMobility g)⁻¹ : ℂ)).comp hLimit
  simpa only [Function.comp_def, alphaSymbol, hZero, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- Finite sums of sampled annular tests of the critical process
converge in characteristic function to the continuum variance. -/
public theorem ou_critical_sampled_annular_limit
    (hLim : MobilityEqLimit.Stmt) (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt)
    (hCrit : CriticalPoint.Stmt) (hCov : CriticalCovariance.Stmt) (hStiff : FlowStiffnessEq.Stmt)
    (hFlow : CriticalFlow.Stmt) (hData : TunedFlowExists.Stmt)
    (hAll : ResponseAllMomenta.Stmt) (hComp : ResponseComparison.Stmt)
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (hPoisson : TorusPoissonSummation.Stmt) (hTori : TunedTori.Stmt)
    (hLocal : CorrectorLocalApproximation.Stmt) (hRev : TorusLangevinStationaryReversible.Stmt)
    (hDyn : CriticalDynamicsTorusLimit.Stmt) (hExTorus : TorusLangevinExists.Stmt)
    (hRest : RestrictNoiseIsWhite.Stmt) (hStat : CriticalLangevinStationaryReversible.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Ioo 0 g₀,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ a > (0 : ℝ), ∀ (K : ℕ) (t : ℕ → ℝ≥0), Monotone t →
        ∀ (f : ℕ → SchwartzTestFn),
        (∀ j, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹) →
      Tendsto (fun R : ℝ => ∫ w, Complex.exp (((∑ k ∈ range K, ∑' x : Site,
        ouSampleWeight (f k) R x * φ (R ^ 2 * t (k + 1)) w x : ℝ) : ℂ) * Complex.I) ∂P)
        atTop (𝓝 (Real.exp (-ouSpectralHeatVariance (range K) (criticalMobility g) (stiffness g)
          (fun j => t (j + 1)) f / 2) : ℂ)) := by
  have hTor := ou_tuned_sampled_torus_gaussian hInf hMob hAll hComp hFlow hEx hId
    hBridge hH hPoisson hTori hLocal hRev
  obtain ⟨D, hb, hTor, hTori, hVol, ⟨_, _, hMob⟩, ⟨C, _, hCov⟩, hStiff, ⟨_, _, _, _, hFlow⟩, hData⟩ :=
    ou_pick_tuned_setup (MobilityAux.tunedEventually_and MobilityAux.tunedEventually_three_le_b
      (MobilityAux.tunedEventually_and hTor (MobilityAux.tunedEventually_and hTori
        (MobilityAux.tunedEventually_and hInf.1 (MobilityAux.tunedEventually_and hMob.1
          (MobilityAux.tunedEventually_and hCov (MobilityAux.tunedEventually_and hStiff
            (MobilityAux.tunedEventually_and hFlow hData))))))))
  have hMarg := ou_small_eventually (ou_tuned_sampled_marginals hDyn hExTorus hRev hRest hCrit hPoisson)
  have heStat := ou_small_eventually hStat
  have heLim := ou_small_eventually hLim
  obtain ⟨d, hd, _, _, _, _, hStatic⟩ := hCrit
  have hSmall : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g ∧ g ≤ d := Filter.Eventually.and self_mem_nhdsWithin
    (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d, hd, fun _ hg => hg.2.le⟩)
  have hFinal : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
      IsCriticalLangevin g ξ φ P →
      ∀ a > (0 : ℝ), ∀ (K : ℕ) (t : ℕ → ℝ≥0), Monotone t →
        ∀ (f : ℕ → SchwartzTestFn),
        (∀ j, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹) →
      Tendsto (fun R : ℝ => ∫ w, Complex.exp (((∑ k ∈ range K, ∑' x : Site,
        ouSampleWeight (f k) R x * φ (R ^ 2 * t (k + 1)) w x : ℝ) : ℂ) * Complex.I) ∂P)
        atTop (𝓝 (Real.exp (-ouSpectralHeatVariance (range K) (criticalMobility g) (stiffness g)
          (fun j => t (j + 1)) f / 2) : ℂ)) := by
    filter_upwards [hTor, hTori, hVol, hMob, hCov, hStiff, hFlow, hData, hMarg, heStat, heLim, hSmall]
      with g hTor hTori hVol hMob hCov hStiff hFlow hData hMarg heStat heLim hg
    intro Ω _ P _ ξ φ hφ a ha K t ht f hf
    obtain ⟨T⟩ := hData
    have hν := hStiff.2.1.1
    have hη := heLim.2.1
    let η := criticalMobility g
    let ν := stiffness g
    have hLaw := heLim.1.isProbabilityMeasure_criticalLaw
    let _ : IsProbabilityMeasure (criticalLaw g) := hLaw
    obtain ⟨_, hShift, hMix, Ghat, hGhat, _⟩ := (hStatic g hg.1 hg.2).2.2.2.2.2.2.2
    have hV := hVol T Ω P ξ φ hφ
    have hInv := ou_inverse_mobility_from_zero hV.2.2.2.2.2.2 (heLim.2.2 Ω P ξ φ hφ).2
      (hMob T Ω P ξ φ hφ).2.1
    have hG := (hCov.2 T).1 Ghat hGhat
    have hInvG := (ae_restrict_iff' (show MeasurableSet brillouinZone from measurableSet_Icc)).mp
      (hV.2.2.2.2.2.1 Ghat hGhat)
    have hS := ou_symbol_small_stiffness D.b (by omega) ν C hν T.critNu T.critG (hStiff.2.2 T)
      (hFlow.2 T).2.2.2.2.2.1 (symbolAtInfinity φ P) Ghat hV.2.2.2.2.1 hV.2.2.2.2.2.2 hInvG hG
    obtain ⟨hMass, hConv⟩ := TunedTori.Stmt.tunedFlow hTori T
    have hσ := (heStat.2 Ω P ξ φ hφ).1
    obtain ⟨I, u, hI, hu, hCouple⟩ :=
      hMarg (show 1 < D.b by omega) T hMass hConv P ξ φ hφ hσ
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hh := hTor T Ω P ξ φ hφ hShift hMix η ν hη hν hInv hS a ha K t ht f hf (ε / 2) (half_pos hε)
    filter_upwards [hh, eventually_gt_atTop (max 0 (a⁻¹ / Real.pi))] with R hR hlarge
    have hR₀ := (le_max_left _ _).trans_lt hlarge
    have hBand : a⁻¹ < Real.pi * R := by
      exact ((div_lt_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans_lt hlarge)).trans_eq (mul_comm _ _)
    have hCv := hCouple hR₀ hBand K t f (fun j _ q hq => (hf j q hq).2)
    have hClose := (Metric.tendsto_nhds.mp hCv) (ε / 2) (half_pos hε)
    obtain ⟨M, hM, hCM⟩ := ((hI.eventually hR).and hClose).exists
    have hM' := hM (Ω × Rnd) (P.prod rnd) (restrictNoise (D.side (I M)) (liftNoise ξ)) (u M) (hu M)
    rw [dist_comm] at hCM
    dsimp only at hM'
    rw [← dist_eq_norm] at hM'
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hCM hM').trans_eq (add_halves ε))
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp hFinal

end Phi44.Proofs
