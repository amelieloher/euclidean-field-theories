module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The finite-depth mobility comparison in Step 7

Response uniqueness makes the limit at a fixed shorter length
uniform over the response families quantified in Lemma 14.4.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.TwoGrad

private theorem torusMomentumBZ_zero (N : ℕ) :
    torusMomentumBZ (0 : TorusSite N) = 0 := by
  funext k
  simp [torusMomentumBZ]

private theorem zero_mem_brillouinZone : (0 : Fin 4 → ℝ) ∈ brillouinZone := by
  exact ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩

/-- At fixed level `i`, the torus response coefficient differs
from the limiting inverse mobility by at most `C g_i` plus an
arbitrary depth error, as used in line 5323. -/
public theorem mobility_compare_at_level (hInf : InfiniteVolume.partLimits.Stmt)
    (hMob : Mobility.partBound.Stmt) (hResp : ResponseFamily.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ T : TunedFlow D g, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ i : ℕ, ∀ ε > (0 : ℝ), ∃ M₀ : ℕ, ∀ M ≥ M₀, 1 ≤ M →
        ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
        |responseCoeff (T.gibbs M) (wave 0) (Z (D.ell i)) - dynInverseMobility φ P| ≤
          C * T.coup M i + ε := by
  classical
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hInf hMob)
  intro D hD
  obtain ⟨hInfD, C, hC, hMobD⟩ := hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [hInfD, hMobD] with g hInfg hMobg
  intro hg T Ω _ P _ ξ φ hφ i ε hε
  have hb : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hr : 0 < D.ell i := pow_pos hb i
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hband : D.ell i ∈ Set.Icc (D.ell i) (D.ell (i + 1)) := by
    refine ⟨le_rfl, ?_⟩
    simp only [TunedSetup.ell, pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hb.le i) hb₁
  have hω : latticeSymbol (0 : Fin 4 → ℝ) ≤ ((D.ell i) ^ 2)⁻¹ := by
    simp only [latticeSymbol, Pi.zero_apply, Real.cos_zero, sub_self, Finset.sum_const_zero, mul_zero,
      inv_nonneg]
    positivity
  have hMobR := (hMobg T Ω P ξ φ hφ).2.2 i (D.ell i) hband 0 hω
  have hEx (M : ℕ) := hResp (D.side M) (T.lam M) g hg 0
  choose A₀ Z₀ G₀ h₀ using fun M => (hEx M).2.2.1
  have hk : Tendsto (fun M => torusMomentumBZ (0 : TorusSite (D.side M))) atTop (𝓝 0) := by
    simp only [torusMomentumBZ_zero]
    exact tendsto_const_nhds
  have hα := ((hInfg T Ω P ξ φ hφ).1 0 zero_mem_brillouinZone (fun _ => 0) hk (D.ell i) hr).2.2
    A₀ Z₀ G₀ (fun M _ => h₀ M) |>.1
  have hα' := Metric.tendsto_nhds.mp hα (ε / 2) (by positivity)
  have hg' := Metric.tendsto_nhds.mp (T.tendsto_coup i) (ε / (2 * C)) (by positivity)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hα'.and hg')
  refine ⟨M₀, fun M hM _ A Z G hZ => ?_⟩
  obtain ⟨hAerr, hgerr⟩ := hM₀ M hM
  have hZeq := ((hEx M).2.2.2 A (A₀ M) Z (Z₀ M) G (G₀ M) hZ (h₀ M) (D.ell i) hr).2.1
  have hαeq : responseCoeff (T.gibbs M) (wave 0) (Z (D.ell i)) =
      responseCoeff (T.gibbs M) (wave 0) (Z₀ M (D.ell i)) := by
    have he : l2Inner (T.gibbs M) (wave 0) (Z (D.ell i)) =
        l2Inner (T.gibbs M) (wave 0) (Z₀ M (D.ell i)) :=
      integral_congr_ae (hZeq.mono fun x hx => congrArg (fun z => star (wave 0 x) * z) hx)
    exact congrArg (fun z : ℂ => z.re / (sqNorm (T.gibbs M) (wave 0)).toReal) he
  rw [hαeq]
  rw [Real.dist_eq] at hAerr hgerr
  have hcoup : C * T.critG i ≤ C * T.coup M i + ε / 2 := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le (T.coup M i - T.critG i)) hC.le
    have he := mul_le_mul_of_nonneg_left hgerr.le hC.le
    have hεc : C * (ε / (2 * C)) = ε / 2 := by field_simp
    linarith only [hh, he, hεc]
  calc
    _ ≤ |responseCoeff (T.gibbs M) (wave 0) (Z₀ M (D.ell i)) -
          alphaSymbol φ P (D.ell i) 0| + |alphaSymbol φ P (D.ell i) 0 - dynInverseMobility φ P| :=
        abs_sub_le _ _ _
    _ ≤ C * T.coup M i + ε := by
      have hh := abs_sub_comm (alphaSymbol φ P (D.ell i) 0) (dynInverseMobility φ P)
      linarith only [hAerr, hMobR, hcoup, hh]

/-- The lower bound for inverse mobility at line 5234 follows by
taking the two prescribed limits of the lower response bound. -/
public theorem inverse_mobility_ge_one (hInf : InfiniteVolume.partLimits.Stmt)
    (hMob : Mobility.partBound.Stmt) (hComp : ResponseComparison.Stmt)
    (hResp : ResponseFamily.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ _T : TunedFlow D g, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
        1 ≤ dynInverseMobility φ P := by
  classical
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hInf
    (MobilityAux.tunedEventually_and hMob hComp))
  intro D hD
  obtain ⟨hInfD, ⟨_, _, hMobD⟩, _, _, hCompD⟩ := hD
  filter_upwards [hInfD, hMobD, hCompD] with g hInfg hMobg hCompg
  intro hg T Ω _ P _ ξ φ hφ
  choose A Z G hF using fun M => (hResp (D.side M) (T.lam M) g hg 0).2.2.1
  have hk : Tendsto (fun M => torusMomentumBZ (0 : TorusSite (D.side M))) atTop (𝓝 0) := by
    simp only [torusMomentumBZ_zero]
    exact tendsto_const_nhds
  have hα (R : ℝ) (hR : 0 < R) : 1 ≤ alphaSymbol φ P R 0 := by
    have ht := ((hInfg T Ω P ξ φ hφ).1 0 zero_mem_brillouinZone (fun _ => 0) hk R hR).2.2
      A Z G (fun M _ => hF M) |>.1
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact (hCompg T M hM 0 (A M) (Z M) (G M) (hF M) R R hR le_rfl).2.2.2.2.2.1
  apply ge_of_tendsto (hMobg T Ω P ξ φ hφ).2.1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact hα R (zero_lt_one.trans_le hR)

end Phi44.Proofs.TwoGrad
