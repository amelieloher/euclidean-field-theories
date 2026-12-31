module

public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Proofs.P1.OU.MobilityTransfer
public import Phi44.Proofs.P1.OU.TwoRadiusGradient
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The two-radius bound on tuned tori

The first estimate in paper line 4965 follows from the volume limit of
the two mobility coefficients, their small-momentum bounds, and the
normalized form of (e.increment). At each pair of radii, the comparison
is uniform over all modes below the larger-radius energy cutoff.
-/

open Filter MeasureTheory Topology

namespace Phi44.Proofs

/-- Uniform two-radius gradient bound from the hypotheses of Theorem D.
The coefficient budget is the finite squared Fourier norm of the test. -/
public theorem ou_tuned_two_radius_gradient_le
    (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt) (hComp : ResponseComparison.Stmt)
    (hFlow : CriticalFlow.Stmt) (hId : ResponseIdentities.Stmt) (hBridge : TorusSectorResponseBridge.Stmt)
    (hExist : ResponseFamily.ExistsUnique.Stmt) (hH : HResolventExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (n m : ℕ), n ≤ m → ∀ r ∈ Set.Icc (D.ell n) (D.ell (n + 1)),
        ∀ s ∈ Set.Icc (D.ell m) (D.ell (m + 1)), r ≤ s →
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ᶠ M in atTop, ∀ (J : Finset (TorusSite (D.side M))) (c : TorusSite (D.side M) → ℂ),
        (∀ j ∈ J, torusMomentumBZ j ∈ brillouinZone ∧ latticeSymbol (torusMomentumBZ j) ≤ (s ^ 2)⁻¹) →
        let α := fun j u => responseCoeff (T.gibbs M) (wave j) (Z M j u)
        (∫ ψ, ∑ x, ‖∑ j ∈ J, c j * (G M j s ψ x / (α j s : ℂ) - G M j r ψ x / (α j r : ℂ))‖ ^ 2 ∂T.gibbs M) ≤
          C * T.critG n * ∑ j ∈ J, ‖c j‖ ^ 2 := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and hInf.1
      (MobilityAux.tunedEventually_and hMob.1 (MobilityAux.tunedEventually_and hComp hFlow))))
  intro D hData
  obtain ⟨hb, hInf, ⟨C, hC, hMob⟩, ⟨_, _, hComp⟩, c₀, hc₀, U, hU, hFlow⟩ := hData
  refine ⟨4 * (C * (3 + U / c₀)), by positivity, ?_⟩
  filter_upwards [hInf, hMob, hComp, hFlow, self_mem_nhdsWithin] with g hInf hMob hComp hFlow hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ n m hnm r hr s hs hrs A Z G hResp
  let K := brillouinZone ∩ {p | latticeSymbol p ≤ (s ^ 2)⁻¹}
  have hω : Continuous latticeSymbol := by
    unfold latticeSymbol
    fun_prop
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le hω continuous_const)
  have hKB : K ⊆ brillouinZone := Set.inter_subset_left
  have hSize := tendsto_tunedSide_atTop D (show 1 < D.b by omega)
  have hr₀ : 0 < r := (pow_pos (Nat.cast_pos.mpr D.b_pos) n).trans_le hr.1
  have hs₀ : 0 < s := hr₀.trans_le hrs
  let α (M : ℕ) (j : TorusSite (D.side M)) (u : ℝ) :=
    responseCoeff (T.gibbs M) (wave j) (Z M j u)
  have hInfT := hInf T Ω P ξ φ hφ
  have hCont (u : ℝ) (hu : 0 < u) : ContinuousOn (alphaSymbol φ P u) K :=
    (hInfT.2.2.2.1 u hu).2.1.continuousOn
  have hLim (u : ℝ) (hu : 0 < u) (p : Fin 4 → ℝ) (hp : p ∈ K) (j : ∀ M, TorusSite (D.side M))
      (hj : Tendsto (fun M => torusMomentumBZ (j M)) atTop (𝓝 p)) :
      Tendsto (fun M => α M (j M) u) atTop (𝓝 (alphaSymbol φ P u p)) :=
    ((hInfT.1 p hp.1 j hj u hu).2.2
      (fun M => A M (j M)) (fun M => Z M (j M)) (fun M => G M (j M))
      (fun M hM => hResp M hM (j M))).1
  have hMobT := (hMob T Ω P ξ φ hφ).2.2
  have hMobS (p : Fin 4 → ℝ) (hp : p ∈ K) :
      |dynInverseMobility φ P - alphaSymbol φ P s p| ≤ C * T.critG m :=
    hMobT m s hs p hp.2
  have hMobR (p : Fin 4 → ℝ) (hp : p ∈ K) :
      |dynInverseMobility φ P - alphaSymbol φ P r p| ≤ C * T.critG n := by
    apply hMobT n r hr p
    exact hp.2.trans (inv_anti₀ (pow_pos hr₀ _) (pow_le_pow_left₀ hr₀.le hrs 2))
  have hIncr := ou_mobility_increment_transfer hg₀ T hnm hC hc₀ hU
    (fun k => ⟨((hFlow.2 T).2.2.1 k).1, ((hFlow.2 T).2.2.1 k).2.1⟩)
    hK hKB hSize (fun M j => α M j s) (fun M j => α M j r)
    (alphaSymbol φ P s) (alphaSymbol φ P r) (dynInverseMobility φ P)
    (hCont s hs₀) (hCont r hr₀) (hLim s hs₀) (hLim r hr₀) hMobS hMobR
  filter_upwards [hIncr, eventually_ge_atTop (1 : ℕ)] with M hIncr hM J a hJ
  let B := C * (3 + U / c₀) * T.critG n
  have hh := ou_two_radius_slow_gradient_le hExist hId hBridge hH (T.lam M) g hg₀ hr₀ hs₀
    J a (A M) (Z M) (G M) (fun j _ => hResp M hM j) B
    (fun j hj => by
      have hR := hComp T M hM j (A M j) (Z M j) (G M j) (hResp M hM j) s r hr₀ hrs
      have hsmall := hComp T M hM j (A M j) (Z M j) (G M j) (hResp M hM j) r r hr₀ le_rfl
      exact ⟨hsmall.2.2.2.2.2.1, hR.2.2.2.1, hIncr j (hJ j hj), hR.2.2.1⟩)
  dsimp only [B] at hh
  rw [← mul_assoc 4] at hh
  exact hh

end Phi44.Proofs
