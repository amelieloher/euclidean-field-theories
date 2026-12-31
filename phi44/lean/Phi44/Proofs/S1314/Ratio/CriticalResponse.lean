module

public import Phi44.Statements.S1314.Ratio
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Proofs.S1314.Ratio.TorusProjection
import Phi44.Proofs.S1314.Ratio.TorusFluctuation
import Phi44.Proofs.S1314.Ratio.ResponseScale
import Phi44.Proofs.S1314.Ratio.LagLimits
import Phi44.Proofs.S1314.Ratio.Scales
import Phi44.Proofs.S1314.Ratio.TestAlgebra
import Phi44.Proofs.S1314.MobilityExp.Constants
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.TwoGrad.ResponseGradientBound
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.TwoGrad.LinkFamily
import Phi44.Proofs.S1314.TwoGrad.ScaleBounds
import Phi44.Proofs.S1314.Cubic.LowRateTerms
import Phi44.Proofs.S12.Step.GradientDifference
import Phi44.Proofs.S1314.Cubic.TunedEnergy
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsResponseComparison

/-!
# The critical zero-momentum response

Lines 5274–5278 use the cubic norm on a fixed lag, then the thermodynamic
limit at each length in the band. The lag is chosen after the accuracy,
with the bare coupling already fixed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.Ratio

open MobilityAux MobilityExpAux TwoGrad

/-- Zero momentum lies in the Brillouin zone. -/
public theorem zero_in_brillouin : (0 : Fin 4 → ℝ) ∈ brillouinZone := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [Real.pi_pos.le]

private theorem torusMomentumBZ_zero (N : ℕ) : torusMomentumBZ (0 : TorusSite N) = 0 := by
  funext k
  simp [torusMomentumBZ]

private theorem lag_choice {b κ L δ s₀ C C₂ : ℝ} (hb : 1 < b) (hκ : 0 < κ)
    (hδ : 0 < δ) (hs₀ : 0 < s₀) :
    ∃ k : ℕ, 1 ≤ k ∧ L * ((b ^ k) ^ 2)⁻¹ ≤ s₀ ∧
      2 * C₂ * Real.sqrt (1 + k) * b ^ (-(k : ℝ) / 2) +
        C * (1 + L) * (Real.sqrt (1 + k) * (b ^ k)⁻¹ + b ^ (-(4 * κ * k))) ≤ δ := by
  obtain ⟨ha, hb', hc, hd⟩ := mobility_lag_limits hb hκ
  have h₁ := hd.const_mul L
  have h₂ := (ha.const_mul (2 * C₂)).add ((hb'.add hc).const_mul (C * (1 + L)))
  simp only [mul_zero, add_zero, ← mul_assoc] at h₁ h₂
  obtain ⟨k, hk, hs, hd⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((h₁.eventually_le_const hs₀).and (h₂.eventually_le_const hδ))).exists
  exact ⟨k, hk, hs, hd⟩

private theorem abs_center_bound {u b c d : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (_hb : 0 ≤ b)
    (hb' : |b - 1| ≤ d) (hd' : d ≤ 1) (h : |u - b * c| ≤ 2 * d + b * d) :
    |u - c| ≤ (4 + c) * d := by
  have hh : b ≤ 2 := by linarith only [(abs_le.mp hb').2, hd']
  rw [show u - c = (u - b * c) + (b - 1) * c by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hc]
  have h₁ := mul_le_mul_of_nonneg_right hh hd
  have h₂ := mul_le_mul_of_nonneg_right hb' hc
  linarith only [h, h₁, h₂]

/-- The uniform norm asymptotic (e.Wfinite) in square-root form. -/
public theorem critical_response_bands
    (h2 : InfiniteVolume.partLimits.Stmt) (h3 : InfiniteVolume.partBounds.Stmt)
    (h7 : CriticalFlow.Stmt) (h8 : TunedMass.Stmt) (h11 : TwoGradients.Stmt)
    (h12 : CubicIntegral.Stmt) (h13 : Mobility.partBound.Stmt)
    (h14 : TestedEquation.Stmt) (h15 : AveragedGradients.Stmt)
    (h17 : FlowExports.Stmt) (h18 : TransferOfGradients.Stmt) (h19 : ResponseIdentities.Stmt)
    (h20 : ResponseUpToWavelength.Stmt) (h21 : ResponseFamily.ExistsUnique.Stmt)
    (h22 : FormResolvent.ExistsUnique.Stmt) (h24 : TransferMatrix.ExistsUnique.Stmt)
    (h25 : SpinPotential.Regular.Stmt) (h26 : ChainConsistency.Stmt) (h27 : ChainDomination.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ R ∈ Icc (D.ell m) (D.ell (m + 1)),
        0 ≤ responseSqNormZ4 φ P R 0 ∧
        |Real.sqrt (responseSqNormZ4 φ P R 0) / (T.critG m * R) -
          Real.sqrt (dynInverseMobility φ P * cubicIntegral)| ≤ ε := by
  have hProj := torus_projection_comparison h14 h18 h15 h20 h19 h21 h22 h8 h17 flowDomain h26 h27
  have hGrad := response_gradient_bound h20 responseComparison h8 h17 levelLawChain
  have hInput := tuned_inputs h8 h17
  have hLink := tuned_link_family h8 boundsAtEveryField h24 h25
  refine tunedEventually_mono ?_ (tunedEventually_and hProj
    (tunedEventually_and hGrad (tunedEventually_and hInput (tunedEventually_and hLink
      (tunedEventually_and h2 (tunedEventually_and h3 (tunedEventually_and h7
        (tunedEventually_and h11 (tunedEventually_and h12 (tunedEventually_and h13
          (tunedEventually_and h18 (tunedEventually_and h20
            (tunedEventually_and tunedEventually_three_le_b tunedEventually_kap_pos)))))))))))))
  rintro D ⟨⟨Cp, hCp, hProj⟩, ⟨Cd, hCd, hGrad⟩, ⟨c, hc, Cg, hCg, _, _, hInput⟩, hLink,
    hLim, ⟨_, _, hBounds⟩, ⟨cF, hcF, Cf, hCf, hFlow⟩, ⟨C₂, hC₂, hTwo⟩,
    ⟨g₀, hg₀, hCubic⟩, ⟨Ca, hCa, hAlpha⟩, ⟨_, _, Cv, hCv, hTr⟩, ⟨Cu, hCu, hUp⟩, hb3, hκ⟩
  let ρ := 2 * Cg / c
  let V := Real.sqrt 2 * (Real.sqrt Cv * Cd + Cu * ρ)
  let K := Cp + V
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hK : 0 ≤ K := add_nonneg hCp.le hV
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (by omega : 1 < D.b)
  have hb₀ : 0 < (D.b : ℝ) := zero_lt_one.trans hb
  have hβ : 0 ≤ betaStar D.b := by
    unfold betaStar
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_pos hb).le) (by positivity)
  filter_upwards [hProj, hGrad, hInput, hLink, hLim, hBounds, hFlow, hTwo, hAlpha, hTr, hUp,
    Ioo_mem_nhdsGT hg₀] with g hProj hGrad hInput hLink hLim hBounds hFlow hTwo hAlpha hTr hUp hg
  have hg₀' : 0 < g := hg.1
  intro T Ω _ P _ ξ φ hφ ε hε
  let L := dynInverseMobility φ P
  let αc (R : ℝ) := alphaSymbol φ P R 0
  let Wc (R : ℝ) := responseSqNormZ4 φ P R 0
  obtain ⟨_, hαlim, hαBand⟩ := hAlpha T Ω P ξ φ hφ
  have hα₁ (R : ℝ) (hR : 0 < R) : 1 ≤ αc R :=
    ((hBounds T Ω P ξ φ hφ 0 zero_in_brillouin).1 R R hR le_rfl).2.2.2.2.1
  have hL : 1 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hαlim
    ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => hα₁ R hR)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let a := T.critG
  obtain ⟨_, _, hSize, hStep, _, _, _, _⟩ := hFlow.2 T
  have ha (m : ℕ) : 0 < a m := (div_pos hcF (by positivity)).trans_le (hSize m).1
  have haLim := critical_coupling_tendsto_zero (g := g) ha (fun n => (hSize n).2.1)
  have hI : 0 < cubicIntegral := by
    unfold cubicIntegral
    exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)
  let C₀ := Real.sqrt (cubicIntegral / L)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  let d := min 1 (ε / (8 * (1 + L) * (1 + C₀)))
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdε : 8 * (1 + L) * (1 + C₀) * d ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 8 * (1 + L) * (1 + C₀) by positivity)).mp (min_le_right _ _)
  obtain ⟨s₀, hs₀, hCubic⟩ := hCubic (L * d ^ 2) (by positivity)
  obtain ⟨k, hk, hks, hLag⟩ := lag_choice (C := K) (C₂ := C₂) (L := L) hb hκ hd hs₀
  let s₁ := L * (((D.b : ℝ) ^ (k + 1)) ^ 2)⁻¹
  have hs₁ : 0 < s₁ := by dsimp [s₁]; positivity
  have hs₁le : s₁ ≤ s₀ := by
    refine le_trans ?_ hks
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb.le (Nat.le_succ k)) 2)) hL₀.le
  obtain ⟨δ, hδ, hCubic⟩ := hCubic s₁ ⟨hs₁, hs₁le⟩
  obtain ⟨m₁, hm₁⟩ := hTwo T Ω P ξ φ hφ k hk (d / 2) (by positivity)
  have hARlim : Tendsto (fun m : ℕ => αc (D.ell (m - 2 * k))) atTop (𝓝 L) :=
    hαlim.comp ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_sub_atTop_nat (2 * k)))
  have haRatio : Tendsto (fun m => a (m - k) / a m) atTop (𝓝 1) :=
    critical_lag_ratio (e := fun n => ((D.b : ℝ) ^ n) ^ (-cF)) ha haLim hβ hCf.le
      (fun n => Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb.le) (neg_nonpos.mpr hcF.le))
      (fun n => (hStep n).1) k
  have hProd : Tendsto (fun m => (L / αc (D.ell (m - 2 * k))) * (a (m - k) / a m)) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
    have h := (hconst.div hARlim hL₀.ne').mul haRatio
    simpa only [Pi.div_apply, div_self hL₀.ne', one_mul] using h
  have hProd' : ∀ᶠ m : ℕ in atTop, |(L / αc (D.ell (m - 2 * k))) * (a (m - k) / a m) - 1| ≤ d := by
    have h := (hProd.sub_const 1).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually_le_const hd
  have hδlate := (haLim.comp (tendsto_sub_atTop_nat k)).eventually_lt_const hδ
  have hAlate : ∀ᶠ m in atTop, Ca * a m ≤ d := by
    have h := haLim.const_mul Ca
    rw [mul_zero] at h
    exact h.eventually_le_const hd
  have hqσlate := eventual_test_scale (C := Cg) hg₀'
    (show 0 < (((D.b : ℝ) ^ (k + 1)) ^ 2)⁻¹ by positivity) k
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (hProd'.and (hδlate.and (hAlate.and (hqσlate.and
      ((eventually_ge_atTop (4 * k)).and (eventually_ge_atTop m₁))))))
  have hex : ∀ M, ∃ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
      (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G :=
    fun M => (h21 (D.side M) (T.lam M) g hg₀' 0).2.2.1
  choose A Z G hF using hex
  have hTorusLim (R : ℝ) (hR : 0 < R) :=
    (((hLim T Ω P ξ φ hφ).1 0 zero_in_brillouin (fun _ => 0)
      (by simp only [torusMomentumBZ_zero]; exact tendsto_const_nhds) R hR).2.2 A Z G
        (fun M _ => hF M))
  refine ⟨m₀, fun m hm R hR => ?_⟩
  obtain ⟨hProd_m, hδ_m, hA_m, hScale_m, hkm, hm₁'⟩ := hm₀ m hm
  let j := m - k
  let i := m - 2 * k
  let r := D.ell i
  let ℓ := D.ell j
  let σ := ℓ ^ 2 / R ^ 2
  let t := Real.sqrt σ
  have hr : 0 < r := pow_pos hb₀ i
  have hℓ : 0 < ℓ := pow_pos hb₀ j
  have hR₀ : 0 < R := (pow_pos hb₀ m).trans_le hR.1
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have ht : 0 < t := Real.sqrt_pos.mpr hσ
  have htEq : t = ℓ / R := by dsimp only [t, σ]; rw [← div_pow, Real.sqrt_sq (by positivity)]
  have hi : i ≤ j := by dsimp [i, j]; omega
  have hjm : j ≤ m := Nat.sub_le _ _
  have hrℓ : r ≤ ℓ := pow_le_pow_right₀ hb.le hi
  have hrt : r / R ≤ t := htEq ▸ div_le_div_of_nonneg_right hrℓ hR₀.le
  obtain ⟨hσlo, hσhi⟩ := band_sigma_bounds hb.le m k (by omega) hR
  rw [inv_pow ((D.b : ℝ) ^ (k + 1)) 2] at hσlo
  rw [inv_pow ((D.b : ℝ) ^ k) 2] at hσhi
  change (((D.b : ℝ) ^ (k + 1)) ^ 2)⁻¹ ≤ σ at hσlo
  change σ ≤ (((D.b : ℝ) ^ k) ^ 2)⁻¹ at hσhi
  have htHi : t ≤ ((D.b : ℝ) ^ k)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ((D.b : ℝ) ^ k)⁻¹)]
    exact Real.sqrt_le_sqrt (by rw [inv_pow]; exact hσhi)
  have hsBand : L * σ ∈ Icc s₁ s₀ :=
    ⟨mul_le_mul_of_nonneg_left hσlo hL₀.le, (mul_le_mul_of_nonneg_left hσhi hL₀.le).trans hks⟩
  let γ := C₂ * Real.sqrt (1 + k) * (D.b : ℝ) ^ (-(k : ℝ) / 2) + d / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  let rate := (D.b : ℝ) ^ (-(4 * D.kap * (k : ℝ)))
  let err₀ := 2 * γ + K * (1 + L) * (Real.sqrt (1 + k) * ((D.b : ℝ) ^ k)⁻¹ + rate)
  have hErr₀ : err₀ ≤ 2 * d := by dsimp only [err₀, γ, rate]; linarith only [hLag]
  let α (M : ℕ) (u : ℝ) := responseCoeff (T.gibbs M) (wave 0) (Z M u)
  let W (M : ℕ) (u : ℝ) := nonlinearResponse (T.gibbs M) (wave 0) (Z M u)
  let um (M : ℕ) := Real.sqrt (sqNorm (T.gibbs M) (W M R)).toReal / (α M R * T.coup M m * R)
  let bm (M : ℕ) := (L / α M r) * (T.coup M j / T.coup M m)
  let em (M : ℕ) := err₀ + K * (1 + L) * (ℓ ^ 2 / (t * D.ell M ^ 2))
  let u₀ := Real.sqrt (Wc R) / (αc R * a m * R)
  let b₀ := (L / αc r) * (a j / a m)
  have hb₀' : 0 ≤ b₀ := by
    exact mul_nonneg (div_nonneg hL₀.le (zero_le_one.trans (hα₁ r hr))) (div_nonneg (ha j).le (ha m).le)
  have hum : Tendsto um atTop (𝓝 u₀) := by
    have hden : 0 < αc R * a m * R :=
      mul_pos (mul_pos (zero_lt_one.trans_le (hα₁ R hR₀)) (ha m)) hR₀
    exact (hTorusLim R hR₀).2.sqrt.div
      (((hTorusLim R hR₀).1.mul (T.tendsto_coup m)).mul_const R) hden.ne'
  have hbm : Tendsto bm atTop (𝓝 b₀) :=
    (tendsto_const_nhds.div (hTorusLim r hr).1 (zero_lt_one.trans_le (hα₁ r hr)).ne').mul
      ((T.tendsto_coup j).div (T.tendsto_coup m) (ha m).ne')
  have hem : Tendsto em atTop (𝓝 err₀) := by
    have hp : Tendsto (fun M : ℕ => (D.ell M ^ 2)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_atTop₀
        (tendsto_pow_atTop_atTop_of_one_lt hb)
      exact tendsto_inv_atTop_zero.comp (by simpa only [TunedSetup.ell, pow_two] using h)
    have hh := ((hp.const_mul (ℓ ^ 2 / t)).const_mul (K * (1 + L))).const_add err₀
    rw [mul_zero, mul_zero, add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun M => ?_)
    dsimp only [em]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  obtain ⟨M₁, hM₁⟩ := hm₁ m hm₁' (by omega)
  obtain ⟨M₂, hM₂⟩ := hCubic g hg T j
  have hVol : ∀ᶠ M in atTop, ∃ f : ℝ, 0 ≤ bm M ∧ |um M - bm M * f| ≤ em M ∧ |f - C₀| ≤ d := by
    filter_upwards [eventually_ge_atTop (max 1 (max m (max M₁ M₂))),
      (T.tendsto_coup j).eventually_lt_const hδ_m] with M hM hδ_M
    have hM₀ : 1 ≤ M := by omega
    have hmM : m ≤ M := by omega
    have hjM : j ≤ M := hjm.trans hmM
    have hiM : i ≤ M := hi.trans hjM
    let Ch := depthChain D.b D.Q M (T.lam M) g
    let μ := T.gibbs M
    let μj := T.law M j
    let q := T.coup M m
    let qj := T.coup M j
    let F (φ : TorusField (D.side M)) := ((q⁻¹ : ℝ) : ℂ) *
      (W M R φ / (α M R : ℂ) - W M r φ / (α M r : ℂ))
    let GF (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := ((q⁻¹ : ℝ) : ℂ) *
      (G M R φ x / (α M R : ℂ) - G M r φ x / (α M r : ℂ))
    obtain ⟨hSizeM, hX, _, _⟩ := hInput T M hM₀
    have hqσ : qj ≤ σ := ((hSizeM j hjM).2.trans hScale_m).trans hσlo
    obtain ⟨hq, haR, har, hGradF⟩ := hGrad hg₀' T M hM₀ m hmM k hkm (A M) (Z M) (G M) (hF M) R hR
    have hq' : 0 < q := hq
    have hqj : 0 < qj := (by positivity : 0 < c / (g⁻¹ + j)).trans_le (hSizeM j hjM).1
    have haRP := zero_lt_one.trans_le haR
    have harP := zero_lt_one.trans_le har
    obtain ⟨J, hJ⟩ := hLink T M hM₀
    obtain ⟨_, _, ⟨f₀, v₀, hf₀⟩, hCube⟩ := hM₂ M (by omega) hM₀ hjM hδ_M.le (L * σ) hsBand
    have hCube' := hCube f₀ v₀ hf₀
    have hfold : foldMomentum (0 : TorusSite (D.side M)) = (0 : TorusSite (D.levSide M j)) :=
      cubic_foldMomentum_zero
    rw [hfold] at hf₀
    have hdiss := hM₁ M (by omega) hM₀ hjM (A M) (Z M) (G M) (hF M) R hR
    have hProjM := hProj hg₀' T M m k hM₀ hmM hk hkm R hR hjM L γ hL hγ hqσ J hJ
      (A M) (Z M) (G M) (hF M) haR har
      (by simpa only [← Complex.ofReal_inv, L, γ] using hdiss.2.2.2) f₀ v₀ hf₀
    let U (ψ : TorusField (D.levSide M j)) :=
      Ch.spinsTo j hjM (W M R) ψ / ((α M R : ℂ) * (q : ℂ) * (R : ℂ))
    let V₀ (ψ : TorusField (D.levSide M j)) := ((L / α M r * t / q : ℝ) : ℂ) * f₀ ψ
    let αV := Real.sqrt (sqNorm μj U).toReal
    let f := t * Real.sqrt (sqNorm μj f₀).toReal / qj
    have hWeakF : IsWeakGrad μ F GF :=
      normalized_response_weak_grad (hF M R hR₀).2.1 (hF M r hr).2.1 haRP harP rfl rfl
    have hWR : MemLp (W M R) 2 μ := (hF M R hR₀).2.1.1.sub (hX.const_mul _)
    have hWr : MemLp (W M r) 2 μ := (hF M r hr).2.1.1.sub (hX.const_mul _)
    have hUlp : MemLp U 2 μj := ((S12Step.spinsTo_memLp flowDomain h26 hg₀' j hjM _ hWR).1).mul_const _
    have hVlp : MemLp V₀ 2 μj := hf₀.2.2.1.1.const_mul _
    have hNormU : αV = Real.sqrt (sqNorm μj (Ch.spinsTo j hjM (W M R))).toReal / (α M R * q * R) := by
      let Pc : TorusField (D.levSide M j) → ℂ := Ch.spinsTo j hjM (W M R)
      have hPc : MemLp Pc 2 μj := (S12Step.spinsTo_memLp flowDomain h26 hg₀' j hjM _ hWR).1
      let bC := ((α M R : ℂ) * (q : ℂ) * (R : ℂ))⁻¹
      have hh := scalar_norm_mul hPc bC
      have hUdef : U = fun ψ => bC * Pc ψ := by
        funext ψ
        simp only [U, bC, Pc, div_eq_mul_inv, mul_comm]
      have hBc : bC = (((α M R * q * R)⁻¹ : ℝ) : ℂ) := by
        simp only [bC, Complex.ofReal_inv, Complex.ofReal_mul]
      change Real.sqrt (sqNorm μj U).toReal = Real.sqrt (sqNorm μj Pc).toReal / (α M R * q * R)
      rw [hUdef, hh, hBc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have hNormV : Real.sqrt (sqNorm μj V₀).toReal = bm M * f := by
      have hfM : MemLp f₀ 2 μj := hf₀.2.2.1.1
      rw [scalar_norm_mul hfM, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ L / α M r * t / q)]
      change _ = (L / α M r * (qj / q)) * (t * Real.sqrt (sqNorm μj f₀).toReal / qj)
      field_simp [hqj.ne']
    have hPgap : |αV - bm M * f| ≤ 2 * γ + Cp * (1 + L) *
        (r / R + rate + ℓ ^ 2 / (t * D.ell M ^ 2)) := by
      have hh := scalar_norm_gap hUlp hVlp
      rw [hNormV] at hh
      exact hh.trans hProjM
    have hScale :
        Cv * (Ch.extEll 0 / Ch.extEll (0 + (j + 1)))⁻¹ ^ 2 = (Real.sqrt Cv * ℓ) ^ 2 := by
      rw [Nat.zero_add]
      change Cv * (1 / ℓ)⁻¹ ^ 2 = (Real.sqrt Cv * ℓ) ^ 2
      rw [one_div, inv_inv, mul_pow, Real.sq_sqrt hCv.le]
    have hVar ψ := (hTr T M hM₀ J hJ 0 j (by omega)).2.2 F GF hWeakF ψ
    have hVar' ψ :
        Ch.condVarUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) F ψ ≤
          ENNReal.ofReal ((Real.sqrt Cv * ℓ) ^ 2) * Ch.condSqUp 0 (j + 1)
            (by change 0 + (j + 1) ≤ M + 1; omega) (fun φ => ∑ x, ‖GF φ x‖ₑ ^ 2) ψ := by
      have hh := hVar ψ
      change _ ≤ ENNReal.ofReal (Cv * (Ch.extEll 0 / Ch.extEll (0 + (j + 1)))⁻¹ ^ 2) * _ at hh
      rwa [hScale] at hh
    have hFluc := normalized_fluctuation flowDomain h26 h27 hg₀' j hjM (W M R) (W M r) GF
      (α M R) (α M r) q R (Real.sqrt Cv * ℓ) haRP har hq' hR₀ (by positivity) hWR hWr hWeakF hVar'
    have hWold : Real.sqrt (sqNorm μ (W M r)).toReal ≤ (Cu * ρ) * q * r := by
      have h := (hUp T M hM₀ i hiM 0 (by rw [zero_torus_dispersion]; positivity)
        (A M) (Z M) (G M) (hF M)).2.1 r
        ⟨le_rfl, pow_le_pow_right₀ hb.le (Nat.le_succ i)⟩
      have hgi : 0 < T.coup M i := (by positivity : 0 < c / (g⁻¹ + i)).trans_le (hSizeM i hiM).1
      have hco := coupling_compare_of_two_le hc hCg.le hg₀' (by dsimp [i]; omega : m ≤ 2 * i)
        (hSizeM m hmM).1 (hSizeM i hiM).2
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hco hCu.le) hr.le
      exact (cubic_sqrt_toReal_le (by positivity) h.1).trans (by linarith only [hh])
    have hFluc' : |um M - αV| ≤ V * Real.sqrt (1 + k) * t := by
      rw [hNormU]
      have hFlucM : _ ≤ Real.sqrt 2 * (Real.sqrt Cv * ℓ / R *
          Real.sqrt (sqNormField μ GF).toReal + Real.sqrt (sqNorm μ (W M r)).toReal / (q * R)) := hFluc
      refine hFlucM.trans ?_
      have h₁ : Real.sqrt (sqNorm μ (W M r)).toReal / (q * R) ≤ (Cu * ρ) * t := by
        calc
          _ ≤ (Cu * ρ * q * r) / (q * R) := div_le_div_of_nonneg_right hWold (by positivity)
          _ = (Cu * ρ) * (r / R) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hrt (by positivity)
      have hsqrt : 1 ≤ Real.sqrt (1 + (k : ℝ)) := by
        exact (Real.sqrt_one.symm.le).trans (Real.sqrt_le_sqrt
          (le_add_of_nonneg_right (Nat.cast_nonneg k)))
      have hGradM : Real.sqrt (sqNormField μ GF).toReal ≤ Cd * Real.sqrt (1 + k) := hGradF
      have h₂ := mul_le_mul_of_nonneg_left hGradM
        (show 0 ≤ Real.sqrt Cv * ℓ / R by positivity)
      have h₃ := le_mul_of_one_le_right (show 0 ≤ Cu * ρ * t by positivity) hsqrt
      calc
        _ ≤ Real.sqrt 2 * ((Real.sqrt Cv * Cd + Cu * ρ) * Real.sqrt (1 + k) * t) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          have he : Real.sqrt Cv * ℓ / R = Real.sqrt Cv * t := by rw [htEq]; ring
          rw [he] at h₂ ⊢
          nlinarith only [h₁, h₂, h₃]
        _ = _ := by dsimp only [V]; ring
    refine ⟨f, by dsimp [bm]; positivity, ?_, ?_⟩
    · have htri := (abs_add_le (um M - αV) (αV - bm M * f)).trans (add_le_add hFluc' hPgap)
      rw [sub_add_sub_cancel] at htri
      refine htri.trans ?_
      have hsqrt : 1 ≤ Real.sqrt (1 + (k : ℝ)) := by
        exact (Real.sqrt_one.symm.le).trans (Real.sqrt_le_sqrt
          (le_add_of_nonneg_right (Nat.cast_nonneg k)))
      have hrt' : r / R ≤ Real.sqrt (1 + (k : ℝ)) * ((D.b : ℝ) ^ k)⁻¹ :=
        (hrt.trans htHi).trans (le_mul_of_one_le_left (by positivity) hsqrt)
      have h₁ := mul_le_mul_of_nonneg_left htHi
        (show 0 ≤ V * Real.sqrt (1 + (k : ℝ)) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hrt' (show 0 ≤ Cp * (1 + L) by positivity)
      have h₃ := mul_le_mul_of_nonneg_left hL₀.le
        (show 0 ≤ V * Real.sqrt (1 + (k : ℝ)) * ((D.b : ℝ) ^ k)⁻¹ by positivity)
      have h₄ := mul_nonneg (show 0 ≤ V * (1 + L) by positivity)
        (show 0 ≤ rate + ℓ ^ 2 / (t * D.ell M ^ 2) by positivity)
      dsimp only [em, err₀, K]
      nlinarith only [h₁, h₂, h₃, h₄]
    · have hh := cubic_rescaled_norm hL₀ hσ hqj (by positivity : 0 ≤ L * d ^ 2) hI.le
        ENNReal.toReal_nonneg hCube'
      change |f - C₀| ≤ _ at hh
      have hnorm : Real.sqrt (L * d ^ 2 / L) = d := by
        rw [mul_comm, mul_div_cancel_right₀ _ hL₀.ne', Real.sqrt_sq hd.le]
      rwa [hnorm] at hh
  have hu := limit_with_cubic_error hum hbm hem hVol
  have hu' := abs_center_bound hd.le hC₀ hb₀' hProd_m hd₁ (hu.trans (add_le_add hErr₀ le_rfl))
  have hω0 : latticeSymbol 0 = 0 := by simp [latticeSymbol]
  have haR : |αc R - L| ≤ d := by
    rw [abs_sub_comm]
    exact (hαBand m R hR 0 (by rw [hω0]; positivity)).trans hA_m
  have hUnnorm := unnormalize_mobility (zero_lt_one.trans_le (hα₁ R hR₀)) hL hC₀ hd₁ haR
    (show |(Real.sqrt (Wc R) / (a m * R)) / αc R - C₀| ≤ _ from by
      rw [div_div, mul_comm (a m * R), ← mul_assoc]
      exact hu')
  have hCeq : L * C₀ = Real.sqrt (L * cubicIntegral) := by
    dsimp only [C₀]
    calc
      L * Real.sqrt (cubicIntegral / L) = Real.sqrt (L ^ 2) * Real.sqrt (cubicIntegral / L) :=
        congrArg (· * Real.sqrt (cubicIntegral / L)) (Real.sqrt_sq hL₀.le).symm
      _ = _ := by
        rw [← Real.sqrt_mul (sq_nonneg L)]
        congr 1
        field_simp
  have hnonneg : 0 ≤ Wc R :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hTorusLim R hR₀).2
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  exact ⟨hnonneg, by rw [← hCeq]; exact hUnnorm.trans hdε⟩

end Phi44.Proofs.Ratio
