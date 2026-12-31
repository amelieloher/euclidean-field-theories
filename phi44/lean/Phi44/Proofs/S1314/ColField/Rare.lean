module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.ColField.BlockMoment
import Phi44.Proofs.S1314.ColField.Shell
import Phi44.Proofs.S1314.ColField.Energy
import Phi44.Proofs.S1314.ColField.Event
import Phi44.Proofs.S1314.ColField.FourthMoment
import Phi44.Proofs.S1314.ColField.Scale
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S1314.TwoGrad.RareEventShift
import Phi44.Proofs.S12.Metric.TunedMoments
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Rare-event bound for the corrector

The shell error, outer exponential weights, and localized gradient
account for the three terms of paper lines 5202–5221.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.ColField

private theorem fourth_of_eLpNorm {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f : Y → ℂ} (hf : MemLp f 4 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm f 4 μ ≤ ENNReal.ofReal B) :
    (∫ x, ‖f x‖ ^ 4 ∂μ) ≤ B ^ 4 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofNat] at h
  have he (x : Y) : ‖f x‖ ^ (4 : ℝ) = ‖f x‖ ^ (4 : ℕ) := by
    exact Real.rpow_natCast _ _
  simp_rw [he] at h
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ 4 ∂μ := integral_nonneg fun _ => by positivity
  have hb := (ENNReal.ofReal_le_ofReal_iff hB).mp h
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hi _) hb (by norm_num : (0 : ℝ) ≤ 4)
  rwa [← Real.rpow_mul hi, show (4 : ℝ)⁻¹ * 4 = 1 by norm_num, Real.rpow_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hp

private theorem corrector_site_sq {L : ℕ} [NeZero L] {mass g R : ℝ}
    (hBridge : CorrectorResponseBridge.Stmt) (hResp : ResponseFamily.ExistsUnique.Stmt)
    (hD : HasGibbsDensity (gibbsEnergy L mass g)) (hg : 0 < g) (hR : 0 < R)
    {N : TorusField L → TorusSite L → ℂ} {GN}
    (hN : IsCorrector (torusGibbs L mass g) mass g R N GN) (x : TorusSite L) :
    (∫⁻ φ, ‖N φ x‖ₑ ^ 2 ∂torusGibbs L mass g) ≤ 1 := by
  let μ := torusGibbs L mass g
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  obtain ⟨A, Z, G, hF⟩ := (hResp L mass g hg (0 : TorusSite L)).2.2.1
  have hr := hBridge L mass g hg R hR (A R) (Z R) (G R) (hF R hR) N GN hN
  have hi := OneForm.integrableNormSq (hN.2.2.1 x).1.1
  have he (φ : TorusField L) : ‖N φ x‖ₑ ^ 2 = ENNReal.ofReal (‖N φ x‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((hr.2 x).2.2.trans (inv_le_one_of_one_le₀ hr.1))

private theorem sum_square_split {a b : ℂ} : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h' : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith only [h, sq_nonneg (‖a‖ - ‖b‖)]
  have he (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h'' := ENNReal.ofReal_le_ofReal h'
  rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, he, he, he] at h''

private theorem restricted_weight {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (N G U : TorusField L → TorusSite L → ℂ)
    (hN : ∀ i, MemLp (fun φ => N φ i) 2 μ)
    (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ)
    (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ)
    (hEq : ∀ᵐ φ ∂μ, ∀ i, N φ i = G φ i + U φ i)
    (A : Finset (TorusSite L)) (w : TorusSite L → ℝ≥0∞) (hw : ∀ i, w i ≤ 1)
    (t : TorusField L → ℝ≥0∞) (ht : Measurable t) (ht₁ : ∀ φ, t φ ≤ 1) :
    (∫⁻ φ, t φ * ∑ i, w i * ‖N φ i‖ₑ ^ 2 ∂μ) ≤
      2 * (∫⁻ φ, t φ * ∑ i, ‖G φ i‖ₑ ^ 2 ∂μ) +
        2 * (∫⁻ φ, ∑ i ∈ A, ‖U φ i‖ₑ ^ 2 ∂μ) +
        ∑ i ∈ Finset.univ \ A, w i * (∫⁻ φ, ‖N φ i‖ₑ ^ 2 ∂μ) := by
  classical
  let F (φ : TorusField L) := t φ * ∑ i, ‖G φ i‖ₑ ^ 2
  let E (φ : TorusField L) := ∑ i ∈ A, ‖U φ i‖ₑ ^ 2
  let J (φ : TorusField L) := ∑ i ∈ Finset.univ \ A, w i * ‖N φ i‖ₑ ^ 2
  have hFm : AEMeasurable F μ := ht.aemeasurable.mul
    (Finset.aemeasurable_fun_sum _ fun i _ => (hG i).aestronglyMeasurable.aemeasurable.enorm.pow_const _)
  have hEm : AEMeasurable E μ :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hU i).aestronglyMeasurable.aemeasurable.enorm.pow_const _
  have hpt : ∀ᵐ φ ∂μ, t φ * ∑ i, w i * ‖N φ i‖ₑ ^ 2 ≤ 2 * F φ + 2 * E φ + J φ := by
    filter_upwards [hEq] with φ he
    rw [← Finset.sum_sdiff (Finset.subset_univ A), mul_add, add_comm]
    have hi : t φ * (∑ i ∈ A, w i * ‖N φ i‖ₑ ^ 2) ≤ 2 * F φ + 2 * E φ := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ A, (2 * (t φ * ‖G φ i‖ₑ ^ 2) + 2 * ‖U φ i‖ₑ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [he i]
          calc
            _ ≤ t φ * (2 * ‖G φ i‖ₑ ^ 2 + 2 * ‖U φ i‖ₑ ^ 2) :=
              mul_le_mul' le_rfl ((mul_le_mul' (hw i) le_rfl).trans
                ((one_mul _).le.trans sum_square_split))
            _ ≤ _ := by
              rw [mul_add, mul_left_comm (t φ) 2, mul_left_comm (t φ) 2]
              exact add_le_add le_rfl (mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl)
                ((mul_le_mul' (ht₁ φ) (le_refl (‖U φ i‖ₑ ^ 2))).trans_eq (one_mul _)))
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum_of_subset
            (Finset.subset_univ A)))) le_rfl
    exact add_le_add hi ((mul_le_mul' (ht₁ φ) le_rfl).trans_eq (one_mul _))
  refine (lintegral_mono_ae hpt).trans_eq ?_
  have hK : AEMeasurable (fun x => 2 * F x + 2 * E x) μ :=
    (hFm.const_mul 2).add (hEm.const_mul 2)
  rw [lintegral_add_left' hK, lintegral_add_left' (hFm.const_mul _),
    lintegral_const_mul'' _ hFm, lintegral_const_mul'' _ hEm]
  congr 1
  rw [show (∫⁻ φ, J φ ∂μ) = ∫⁻ φ, ∑ i ∈ Finset.univ \ A, w i * ‖N φ i‖ₑ ^ 2 ∂μ from rfl,
    lintegral_finsetSum']
  · exact Finset.sum_congr rfl fun i _ => lintegral_const_mul'' _
      ((hN i).aestronglyMeasurable.aemeasurable.enorm.pow_const _)
  · exact fun i _ => ((hN i).aestronglyMeasurable.aemeasurable.enorm.pow_const _).const_mul _

private theorem scale_ratios {l R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    let p := max l R
    let ρ := l / R + R / l
    p ^ 4 ≤ l ^ 4 * ρ ^ 6 ∧
      (R ^ 2)⁻¹ * p ^ 6 ≤ l ^ 4 * ρ ^ 6 ∧
      (l ^ 2)⁻¹ * p ^ 6 ≤ l ^ 4 * ρ ^ 6 := by
  intro p ρ
  have hρ : 1 ≤ ρ := by
    rcases le_total l R with h | h
    · exact (one_le_div hl).2 h |>.trans (le_add_of_nonneg_left (by positivity))
    · exact (one_le_div hR).2 h |>.trans (le_add_of_nonneg_right (by positivity))
  have hp : p ≤ l * ρ := by
    apply max_le
    · exact le_mul_of_one_le_right hl.le hρ
    · have h := le_add_of_nonneg_left (a := R / l) (div_nonneg hl.le hR.le)
      calc
        _ = l * (R / l) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h hl.le
  have hpow (n : ℕ) : p ^ n ≤ l ^ n * ρ ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hl.le.trans (le_max_left _ _)) hp _
  refine ⟨(hpow 4).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by decide)) (by positivity)), ?_, ?_⟩
  · rcases le_total l R with h | h
    · have he : (R ^ 2)⁻¹ * p ^ 6 = p ^ 4 := by
        dsimp only [p]
        rw [max_eq_right h]
        field_simp
      rw [he]
      exact (hpow 4).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by decide)) (by positivity))
    · dsimp only [p]
      rw [max_eq_left h]
      have hratio : (l / R) ^ 2 ≤ ρ ^ 6 := by
        exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2).trans
          (pow_le_pow_right₀ hρ (by decide))
      calc
        _ = l ^ 4 * (l / R) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)
  · calc
      _ ≤ (l ^ 2)⁻¹ * (l ^ 6 * ρ ^ 6) := mul_le_mul_of_nonneg_left (hpow 6) (by positivity)
      _ = _ := by field_simp

private theorem outer_bound {L : ℕ} [NeZero L] {c l a γ : ℝ} (hc : 0 < c) (hl : 1 ≤ l)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (ha : 4 * l * |Real.log γ| ≤ c * a) :
    ∑ i ∈ Finset.univ \ Finset.univ.filter (fun x : TorusSite L => (torusDist1 x 0 : ℝ) ≤ a / 2),
      Real.exp (-(2 * c * torusDist i 0 / l)) ≤ (2 + 8 / c) ^ 4 * l ^ 4 * γ := by
  classical
  let A := Finset.univ.filter (fun x : TorusSite L => (torusDist1 x 0 : ℝ) ≤ a / 2)
  have hl₀ := zero_lt_one.trans_le hl
  have hlog := Real.log_nonpos hγ.1.le hγ.2
  have hpoint (i : TorusSite L) (hi : i ∈ Finset.univ \ A) :
      Real.exp (-(2 * c * torusDist i 0 / l)) ≤ γ * Real.exp (-(c * torusDist 0 i / l)) := by
    have hh : a / 2 < (torusDist1 i 0 : ℝ) := by
      exact lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hd := torusDist1_le_two_dist i 0
    have hcd : c * (a / 4) ≤ c * torusDist i 0 := mul_le_mul_of_nonneg_left
      (by linarith only [hh, hd]) hc.le
    rw [abs_of_nonpos hlog] at ha
    rw [← Real.exp_log hγ.1, ← Real.exp_add, torusDist_comm 0 i]
    apply Real.exp_le_exp.mpr
    have hr : -(Real.log γ) * l ≤ c * torusDist i 0 := by linarith only [ha, hcd]
    have hdiv : -Real.log γ ≤ c * torusDist i 0 / l := (le_div_iff₀ hl₀).2 hr
    simp only [div_eq_mul_inv] at hdiv ⊢
    linarith only [hdiv]
  change ∑ i ∈ Finset.univ \ A, _ ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.univ \ A, γ * Real.exp (-(c * torusDist 0 i / l)) :=
      Finset.sum_le_sum hpoint
    _ ≤ γ * ∑ i : TorusSite L, Real.exp (-(c * torusDist 0 i / l)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => mul_nonneg hγ.1.le (Real.exp_nonneg _))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (exponential_mass hc hl (0 : TorusSite L)) hγ.1.le).trans_eq (mul_comm _ _)

private theorem tuned_base_odd : TunedSetup.Eventually (fun D => Odd D.b) := by
  unfold TunedSetup.Eventually
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h =>
    Eventually.of_forall fun _ _ _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => h

/-- The rare-event estimate in Lemma 14.3(i). -/
public theorem corrector_rare
    (hCol : Corrector.Stmt) (hBridge : CorrectorResponseBridge.Stmt)
    (hScore : NoiseScore.Stmt) (hRes : HResolventExistsUnique.Stmt)
    (hOne : OneFormIdentity.Stmt) (hFlow : FlowExports.Stmt)
    (hResp : ResponseFamily.ExistsUnique.Stmt) (hLaw : LevelLawChain.Stmt)
    (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∀ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      ∀ R : ℝ, 1 ≤ R → ∀ (j : ℕ) (hj : j ≤ M) (E : Set (TorusField (D.levSide M j))), MeasurableSet E →
      ∀ γ ∈ Set.Ioc (0 : ℝ) 1, T.law M j E ≤ ENNReal.ofReal γ →
      C * (1 + |Real.log γ|) * max (D.ell j) R ≤ D.ell M →
      ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g R N GN →
        ENNReal.ofReal ((D.ell j ^ 4)⁻¹) *
          ∫⁻ ψ in E, ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x 0 / D.ell j))) * ‖N φ x‖ₑ ^ 2
            ∂(depthChain D.b D.Q M (T.lam M) g).spinsLawGiven j hj ψ ∂T.law M j ≤
          ENNReal.ofReal (C * (D.ell j / R + R / D.ell j) ^ 6 * γ ^ (1 / 5 : ℝ)) := by
  obtain ⟨H, hH, hlog⟩ := log_absorption
  obtain ⟨S, hS, hShell⟩ := shell_resolvent_bound hCol hRes
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and tuned_base_odd
      (metric_tuned_site_moments hFlow)))
  intro D ⟨hb, hOdd, B, hB, hMom⟩ c hc
  obtain ⟨K, hK, hEvent⟩ := scored_event_weight hScore hLaw hCons D.b
  let A₀ := max 128 (16 / c)
  let A₁ := (D.b : ℝ) * A₀
  let B₀ := B * Real.sqrt 6
  let F₀ := (2 + 8 / c) ^ 4
  let C₀ := (2 * (1 + K) * B₀ ^ 2 * A₁ ^ 6 + 2 * S * A₁ ^ 4 + F₀) * H
  let C := max A₀ C₀
  have hA₀ : 0 < A₀ := (by norm_num : (0 : ℝ) < 128).trans_le (le_max_left _ _)
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  have hb₀ : 0 < (D.b : ℝ) := by exact_mod_cast D.b_pos
  refine ⟨C, hA₀.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hMom, self_mem_nhdsWithin] with g hMom hg
  change 0 < g at hg
  intro T M hM R hR j hj E hE γ hγ hProb hDepth N GN hN
  classical
  let l := D.ell j
  let r := max l R
  let ρ := l / R + R / l
  let q := 1 + |Real.log γ|
  have hl : 1 ≤ l := one_le_pow₀ (show (1 : ℝ) ≤ D.b by exact_mod_cast (show 1 ≤ D.b by omega))
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_lt_one.trans_le hR
  have hr : 1 ≤ r := hl.trans (le_max_left _ _)
  have hq : 1 ≤ q := le_add_of_nonneg_right (abs_nonneg _)
  have hDepth' : A₀ * q * r ≤ D.ell M := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left A₀ C₀) (zero_le_one.trans hq)) (zero_le_one.trans hr)).trans hDepth
  have hAq : A₀ ≤ A₀ * q * r := (le_mul_of_one_le_right hA₀.le hq).trans
    (le_mul_of_one_le_right (by positivity) hr)
  obtain ⟨m, hm, hs, hs'⟩ := cutoff_scale M ((by norm_num : (1 : ℝ) < 128).trans_le
    ((le_max_left (128 : ℝ) (16 / c)).trans hAq)) hDepth'
  let s := D.ell m
  let a := s / 4
  change A₀ * q * r ≤ s at hs
  have hs₀ : 0 < s := pow_pos hb₀ _
  have h128 : 128 ≤ s := (le_max_left (128 : ℝ) (16 / c)).trans (hAq.trans hs)
  have haR : R ≤ a := by
    have hh : 128 * R ≤ A₀ * q * r := by
      exact mul_le_mul ((le_max_left (128 : ℝ) (16 / c)).trans
        (le_mul_of_one_le_right hA₀.le hq)) (le_max_right _ _) hR₀.le (mul_nonneg hA₀.le (zero_le_one.trans hq))
    linarith only [hh.trans hs, hR₀, show a = s / 4 from rfl]
  have hsize : s ≤ A₁ * q * r := hs'.trans_eq (by dsimp only [A₁]; ring)
  have hGe : 4 * l * |Real.log γ| ≤ c * a := by
    have hh : (16 / c) * |Real.log γ| * l ≤ A₀ * q * r := by
      gcongr
      · exact le_max_right _ _
      · exact le_add_of_nonneg_left zero_le_one
      · exact le_max_left _ _
    have h := mul_le_mul_of_nonneg_left (hh.trans hs) hc.le
    rw [show c * (16 / c * |Real.log γ| * l) = 16 * l * |Real.log γ| by field_simp] at h
    linarith only [h, show c * a = c * s / 4 by dsimp only [a]; ring]
  have hRe : Real.exp (-(a / (32 * R))) ≤ γ := by
    have hh : 128 * |Real.log γ| * R ≤ A₀ * q * r := by
      gcongr
      · exact le_max_left _ _
      · exact le_add_of_nonneg_left zero_le_one
      · exact le_max_right _ _
    have hlγ := Real.log_nonpos hγ.1.le hγ.2
    rw [abs_of_nonpos hlγ] at hh
    rw [← Real.exp_log hγ.1]
    apply Real.exp_le_exp.mpr
    have hh' : -Real.log γ ≤ a / (32 * R) := (le_div_iff₀ (by positivity)).mpr (by
      have h := hh.trans hs
      dsimp only [a]
      nlinarith only [h])
    exact neg_le.mp hh'
  let L := D.side M
  let μ := T.gibbs M
  let ν := T.law M j
  let Ch := depthChain D.b D.Q M (T.lam M) g
  let hL := covariance_levelSide_split D.b D.Q M m hm
  let h (x : TorusSite L) := (blockCutoff hL x : ℂ)
  have hDensity : HasGibbsDensity (gibbsEnergy L (T.lam M) g) :=
    (hLaw D.b D.Q M (T.lam M) g hg).1
  let : IsProbabilityMeasure (torusGibbs L (T.lam M) g) := hDensity.isProbabilityMeasure
  let : IsProbabilityMeasure μ := hDensity.isProbabilityMeasure
  have hcont : Continuous (gibbsEnergy L (T.lam M) g) := by unfold gibbsEnergy torusGrad; fun_prop
  have hL₃ : 3 ≤ L := by
    have hbM : D.b ≤ D.b ^ M := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ D.b by omega) hM
    unfold L TunedSetup.side levelSide
    rw [Nat.sub_zero]
    exact hb.trans (hbM.trans (Nat.le_mul_of_pos_left _ D.Q_pos))
  obtain ⟨τ, hτ, hdτ, hgradτ, hmean, hWeight⟩ := hEvent D.Q M (T.lam M) g hg j hj E hE
  change (∫⁻ x, ENNReal.ofReal (τ x) ∂μ) = ν E at hmean
  change (ν.restrict E).bind (Ch.spinsLawGiven j hj) = μ.withDensity (fun x => ENNReal.ofReal (τ x)) at hWeight
  have hmτ : Measurable τ := by
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.comp hdτ.continuous).measurable
  have hmass : (∫ x, τ x ∂μ) ≤ γ := by
    calc
      _ = (∫⁻ x, ENNReal.ofReal (τ x) ∂μ).toReal := integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => (hτ x).1) hmτ.aestronglyMeasurable
      _ = (ν E).toReal := congrArg ENNReal.toReal hmean
      _ ≤ γ := ENNReal.toReal_le_of_le_ofReal hγ.1.le hProb
  obtain ⟨U, G, W, hU, hG⟩ := localized_resolvent hOne hResp hDensity hg hR₀ h
  obtain ⟨V, Z, hV⟩ := (hRes L (T.lam M) g hg R hR₀ (fun _ x => 1 - h x)
    (fun x => memLp_const _)).1
  have hSum := add_resolvent hG hV
  have hh : (fun (_ : TorusField L) (x : TorusSite L) => h x + (1 - h x)) = fun _ _ => 1 :=
    funext fun _ => funext fun _ => by ring
  rw [hh] at hSum
  have hEq : ∀ᵐ φ ∂μ, ∀ i, N φ i = G φ i + V φ i := ae_all_iff.mpr
    ((hRes L (T.lam M) g hg R hR₀ (fun _ _ => 1) (fun _ => memLp_const _)).2 N GN _ _ hN hSum)
  obtain ⟨hf, hfB⟩ := block_source_fourth hLaw hg hOdd hB (hMom T M hM).2 m hm
  change MemLp (spinLinear h) 4 μ at hf
  change eLpNorm (spinLinear h) 4 μ ≤ ENNReal.ofReal (B₀ * s ^ 3) at hfB
  have hBs : 0 < B₀ * s ^ 3 := by positivity
  have hfB' := fourth_of_eLpNorm hf hBs.le hfB
  have hsR : 0 < (R ^ 2)⁻¹ := by positivity
  obtain ⟨hU₄, hU₄'⟩ := scalar_resolvent_fourth_moment hcont hDensity hsR hU hf
  have hGE := weighted_resolvent_energy hcont hDensity hsR hU hf hU₄ hdτ hτ
    (div_nonneg hK.le (sq_nonneg l)) hγ.1 hγ.2 hBs hgradτ hmass hfB' (hU₄'.trans hfB')
    (scalar_resolvent_energy hDensity hsR hU hf hBs hfB')
  let A := Finset.univ.filter (fun x : TorusSite L => (torusDist1 x 0 : ℝ) ≤ a / 2)
  let w (x : TorusSite L) := ENNReal.ofReal (Real.exp (-(2 * c * torusDist x 0 / l)))
  have hw (x) : w x ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by
      apply neg_nonpos.mpr
      have hn : 0 ≤ torusDist x (0 : TorusSite L) := Real.sqrt_nonneg _
      exact div_nonneg (mul_nonneg (by positivity) hn) hl₀.le))
  have hVE := hShell hL₃ hg (inferInstance : IsProbabilityMeasure μ) hR haR (fun x => 1 - h x)
    (fun x => by
      have hb := (blockCutoff_bounds hL x).1
      dsimp only [h]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hb.2)]
      linarith only [hb.1])
    (fun x hx => by
      have ha' : a ≤ ((D.b ^ m : ℕ) : ℝ) / 2 - 1 := by
        push_cast
        change s / 4 ≤ s / 2 - 1
        linarith only [h128]
      dsimp only [h]
      rw [(blockCutoff_bounds hL x).2 (hx.trans_le ha'), Complex.ofReal_one, sub_self])
    V Z hV
  have hNm (x : TorusSite L) : MemLp (fun φ => N φ x) 2 μ := (hN.2.2.1 x).1.1
  let QN (φ : TorusField L) := ∑ x, w x * ‖N φ x‖ₑ ^ 2
  have hQNm : AEMeasurable QN μ := Finset.aemeasurable_fun_sum _ fun x _ =>
    ((hNm x).aestronglyMeasurable.aemeasurable.enorm.pow_const _).const_mul _
  have hma : Measurable (Ch.spinsLawGiven j hj) :=
    (TwoGrad.spinsLawGiven_marginal (TwoGrad.flowDomain_from_levelLaw hLaw) hCons
      D.b D.Q M (T.lam M) g hg j hj).1
  have hIntegral : (∫⁻ ψ in E, ∫⁻ φ, QN φ ∂Ch.spinsLawGiven j hj ψ ∂ν) =
      ∫⁻ φ, ENNReal.ofReal (τ φ) * QN φ ∂μ := by
    have hi : AEMeasurable QN ((ν.restrict E).bind (Ch.spinsLawGiven j hj)) := by
      exact hWeight.symm ▸ hQNm.mono_ac (withDensity_absolutelyContinuous _ _)
    calc
      _ = ∫⁻ φ, QN φ ∂(ν.restrict E).bind (Ch.spinsLawGiven j hj) :=
        (Measure.lintegral_bind hma.aemeasurable hi).symm
      _ = ∫⁻ φ, QN φ ∂μ.withDensity (fun x => ENNReal.ofReal (τ x)) :=
        congrArg (fun m : Measure (TorusField L) => ∫⁻ φ, QN φ ∂m) hWeight
      _ = _ := lintegral_withDensity_eq_lintegral_mul₀ hmτ.ennreal_ofReal.aemeasurable hQNm
  have hSplit := restricted_weight N G V hNm hU.1.2.1 (fun i => (hV.2.2.1 i).1.1)
    hEq A w hw (fun x => ENNReal.ofReal (τ x)) hmτ.ennreal_ofReal
    (fun x => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hτ x).2)
  have hFar : ∑ i ∈ Finset.univ \ A, w i * (∫⁻ φ, ‖N φ i‖ₑ ^ 2 ∂μ) ≤
      ENNReal.ofReal (F₀ * l ^ 4 * γ) := by
    refine (Finset.sum_le_sum (fun i _ =>
      (mul_le_mul' le_rfl (corrector_site_sq hBridge hResp hDensity hg hR₀ hN i)).trans_eq (mul_one _))).trans ?_
    dsimp only [w]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (outer_bound hc hl hγ hGe)
  change ENNReal.ofReal (l ^ 4)⁻¹ * (∫⁻ ψ in E, ∫⁻ φ, QN φ ∂Ch.spinsLawGiven j hj ψ ∂ν) ≤ _
  rw [hIntegral]
  have hi := hSplit.trans (add_le_add (add_le_add (mul_le_mul' le_rfl hGE) (mul_le_mul' le_rfl hVE)) hFar)
  have hraw : (∫⁻ φ, ENNReal.ofReal (τ φ) * QN φ ∂μ) ≤
      ENNReal.ofReal (2 * (((R ^ 2)⁻¹ + K / l ^ 2) * Real.sqrt (Real.sqrt γ) * (B₀ * s ^ 3) ^ 2) +
        2 * (S * a ^ 4 * Real.exp (-(a / (32 * R)))) + F₀ * l ^ 4 * γ) := by
    refine hi.trans_eq ?_
    have h₁ : 0 ≤ ((R ^ 2)⁻¹ + K / l ^ 2) * Real.sqrt (Real.sqrt γ) * (B₀ * s ^ 3) ^ 2 :=
      mul_nonneg (mul_nonneg (add_nonneg hsR.le (div_nonneg hK.le (sq_nonneg l))) (Real.sqrt_nonneg _))
        (sq_nonneg _)
    have h₂ : 0 ≤ S * a ^ 4 * Real.exp (-(a / (32 * R))) := by positivity
    have h₃ : 0 ≤ F₀ * l ^ 4 * γ := mul_nonneg (by dsimp only [F₀]; positivity) hγ.1.le
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) h₁) (mul_nonneg (by norm_num) h₂)) h₃,
      ENNReal.ofReal_add (mul_nonneg (by norm_num) h₁) (mul_nonneg (by norm_num) h₂)]
    simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
  have hρ : 1 ≤ ρ := by
    rcases le_total l R with h | h
    · exact ((one_le_div hl₀).2 h).trans (le_add_of_nonneg_left (by positivity))
    · exact ((one_le_div hR₀).2 h).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hp4, hpR, hpl⟩ := scale_ratios hl₀ hR₀
  have hsmall : γ ≤ Real.sqrt (Real.sqrt γ) := by
    have haux {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : x ≤ Real.sqrt x :=
      (Real.le_sqrt hx.1 hx.1).2 (by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    exact (haux ⟨hγ.1.le, hγ.2⟩).trans (haux ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).2 hγ.2⟩)
  have hq4 : q ^ 4 ≤ q ^ 6 := pow_le_pow_right₀ hq (by decide)
  have hS6 : s ^ 6 ≤ A₁ ^ 6 * q ^ 6 * r ^ 6 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ hs₀.le hsize _
  have hS4 : a ^ 4 ≤ A₁ ^ 4 * q ^ 6 * r ^ 4 := by
    calc
      _ ≤ s ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hs₀, show a = s / 4 from rfl]) _
      _ ≤ (A₁ * q * r) ^ 4 := pow_le_pow_left₀ hs₀.le hsize _
      _ ≤ _ := by rw [mul_pow, mul_pow]; gcongr
  have hScoeff : ((R ^ 2)⁻¹ + K / l ^ 2) * r ^ 6 ≤ (1 + K) * (l ^ 4 * ρ ^ 6) := by
    calc
      _ = (R ^ 2)⁻¹ * r ^ 6 + K * ((l ^ 2)⁻¹ * r ^ 6) := by ring
      _ ≤ l ^ 4 * ρ ^ 6 + K * (l ^ 4 * ρ ^ 6) := add_le_add hpR (mul_le_mul_of_nonneg_left hpl hK.le)
      _ = _ := by ring
  have hGbound :
      ((R ^ 2)⁻¹ + K / l ^ 2) * Real.sqrt (Real.sqrt γ) * (B₀ * s ^ 3) ^ 2 ≤
        (1 + K) * B₀ ^ 2 * A₁ ^ 6 * (l ^ 4 * ρ ^ 6) * (q ^ 6 * Real.sqrt (Real.sqrt γ)) := by
    calc
      _ = (B₀ ^ 2 * Real.sqrt (Real.sqrt γ)) * (((R ^ 2)⁻¹ + K / l ^ 2) * s ^ 6) := by ring
      _ ≤ (B₀ ^ 2 * Real.sqrt (Real.sqrt γ)) * (((R ^ 2)⁻¹ + K / l ^ 2) * (A₁ ^ 6 * q ^ 6 * r ^ 6)) := by
        gcongr
      _ = (B₀ ^ 2 * Real.sqrt (Real.sqrt γ) * (A₁ ^ 6 * q ^ 6)) *
        (((R ^ 2)⁻¹ + K / l ^ 2) * r ^ 6) := by ring
      _ ≤ (B₀ ^ 2 * Real.sqrt (Real.sqrt γ) * (A₁ ^ 6 * q ^ 6)) * ((1 + K) * (l ^ 4 * ρ ^ 6)) := by
        gcongr
      _ = _ := by ring
  have hVbound : S * a ^ 4 * Real.exp (-(a / (32 * R))) ≤
      S * A₁ ^ 4 * (l ^ 4 * ρ ^ 6) * (q ^ 6 * Real.sqrt (Real.sqrt γ)) := by
    calc
      _ ≤ S * (A₁ ^ 4 * q ^ 6 * r ^ 4) * Real.sqrt (Real.sqrt γ) := by gcongr; exact hRe.trans hsmall
      _ = S * A₁ ^ 4 * (q ^ 6 * Real.sqrt (Real.sqrt γ)) * r ^ 4 := by ring
      _ ≤ S * A₁ ^ 4 * (q ^ 6 * Real.sqrt (Real.sqrt γ)) * (l ^ 4 * ρ ^ 6) := by gcongr
      _ = _ := by ring
  have hFbound : F₀ * l ^ 4 * γ ≤ F₀ * (l ^ 4 * ρ ^ 6) * (q ^ 6 * Real.sqrt (Real.sqrt γ)) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ))
        (by dsimp only [F₀]; positivity)
    · exact hsmall.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hq))
    · exact hγ.1.le
    · dsimp only [F₀]
      positivity
  have htotal :
      2 * (((R ^ 2)⁻¹ + K / l ^ 2) * Real.sqrt (Real.sqrt γ) * (B₀ * s ^ 3) ^ 2) +
        2 * (S * a ^ 4 * Real.exp (-(a / (32 * R)))) + F₀ * l ^ 4 * γ ≤
      C * (l ^ 4 * ρ ^ 6) * γ ^ (1 / 5 : ℝ) := by
    calc
      _ ≤ 2 * ((1 + K) * B₀ ^ 2 * A₁ ^ 6 * (l ^ 4 * ρ ^ 6) * (q ^ 6 * Real.sqrt (Real.sqrt γ))) +
        2 * (S * A₁ ^ 4 * (l ^ 4 * ρ ^ 6) * (q ^ 6 * Real.sqrt (Real.sqrt γ))) +
        F₀ * (l ^ 4 * ρ ^ 6) * (q ^ 6 * Real.sqrt (Real.sqrt γ)) := by gcongr
      _ = (2 * (1 + K) * B₀ ^ 2 * A₁ ^ 6 + 2 * S * A₁ ^ 4 + F₀) *
        (l ^ 4 * ρ ^ 6) * (q ^ 6 * Real.sqrt (Real.sqrt γ)) := by ring
      _ ≤ _ := by
        have hlog' := hlog γ hγ
        change q ^ 6 * Real.sqrt (Real.sqrt γ) ≤ _ at hlog'
        calc
          _ ≤ (2 * (1 + K) * B₀ ^ 2 * A₁ ^ 6 + 2 * S * A₁ ^ 4 + F₀) *
            (l ^ 4 * ρ ^ 6) * (H * γ ^ (1 / 5 : ℝ)) := by gcongr
          _ = C₀ * (l ^ 4 * ρ ^ 6) * γ ^ (1 / 5 : ℝ) := by dsimp only [C₀]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.rpow_nonneg hγ.1.le _)
  refine (mul_le_mul' le_rfl (hraw.trans (ENNReal.ofReal_le_ofReal htotal))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change (l ^ 4)⁻¹ * (C * (l ^ 4 * ρ ^ 6) * γ ^ (1 / 5 : ℝ)) = C * ρ ^ 6 * γ ^ (1 / 5 : ℝ)
  field_simp

end Phi44.Proofs.ColField
