module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.Main.TheoremB.BlockMoments
import Phi44Eps.Proofs.Main.TheoremB.Main
import Phi44Eps.Proofs.S1112.Fourth.Lattice
import Phi44Eps.Proofs.S1112.Fourth.Limits
import Phi44Eps.Proofs.S1112.Limit.JointLaws
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The limit is not Gaussian

Paper `paper/phi44eps.tex`, lines 3853–3857. For `0 ≤ f ∈ C_c(ℝ³)` with `f ≥ 1` on the unit cube, minus the fourth cumulant of `Φ_R(f)` is at least that of the block spin, which is at least `c g_R ≥ cε` by (e.thm.Bblock) and (e.thm.Alate).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open ScalingFour ScalingLimit

/-- Minus the fourth cumulant of a variable with mean zero. The proof is that of `TheoremB.blockQuartic_moments`. -/
private theorem neg_cumulant_eq {μ : Measure Field} {V : Field → ℝ} (hm : Measurable V) (h0 : ∫ φ, V φ ∂μ = 0) :
    -jointCumulant μ (fun _ : Fin 4 => V) = 3 * (∫ φ, V φ ^ 2 ∂μ) ^ 2 - ∫ φ, V φ ^ 4 ∂μ := by
  let ν := μ.map (fun φ => fun _ : Unit => V φ)
  have hm' : Measurable (fun φ => fun _ : Unit => V φ) := Measurable.of_eval fun _ => hm
  have hmap (S : Finset (Fin 4)) : (∫ φ, ∏ _i ∈ S, φ () ∂ν) = ∫ φ, ∏ _i ∈ S, V φ ∂μ :=
    integral_map hm'.aemeasurable (by fun_prop : Measurable (fun φ : Unit → ℝ => ∏ _i ∈ S, φ ())).aestronglyMeasurable
  have hmean : ∀ i : Fin 4, ∫ φ, φ ((fun _ : Fin 4 => ()) i) ∂ν = 0 := by
    intro i
    simpa only [prod_singleton, h0] using hmap {i}
  have hc := TwoCurrents.signedCumulant_four ν (fun _ : Fin 4 => ()) hmean
  have h2 : (∫ φ, φ () * φ () ∂ν) = ∫ φ, V φ ^ 2 ∂μ := by
    rw [integral_map hm'.aemeasurable (by fun_prop : Measurable (fun φ : Unit → ℝ => φ () * φ ())).aestronglyMeasurable]
    simp only [pow_two]
  rw [h2] at hc
  have h4 : (∫ φ, ∏ _i : Fin 4, φ () ∂ν) = ∫ φ, V φ ^ 4 ∂μ := by rw [hmap (Finset.univ : Finset (Fin 4))]; simp
  rw [h4] at hc
  have he : signedCumulant ν (fun _ : Fin 4 => ()) = -jointCumulant μ (fun _ : Fin 4 => V) := by
    rw [signedCumulant, jointCumulant, jointCumulant]
    simp only [Fintype.card_fin, show 4 / 2 - 1 = 1 by decide, pow_one, neg_one_mul, hmap]
  rw [he] at hc
  linarith

/-- The powers of `Φ_R(f)` for one function `f`. -/
private theorem tendsto_power {ε : ℝ} {f : Space → ℝ} (hf : IsCc f)
    (h : ConvergesWithMoments (fun R : ℝ => rescaledLaw ε 1 R fun _ : Fin 1 => f) atTop (scalingLaw ε fun _ : Fin 1 => f)) (k : ℕ) :
    Integrable (fun y => y ^ k) (scalingLaw₁ ε f) ∧ Tendsto (fun R : ℝ => ∫ φ, rescaledField ε R f φ ^ k ∂criticalLaw ε 1) atTop (𝓝 (∫ y, y ^ k ∂scalingLaw₁ ε f)) := by
  have hb : ExpBounded fun y : Fin 1 → ℝ => y 0 ^ k := by
    have h1 := Lebowitz.expBounded_prod (univ : Finset (Fin k)) (fun _ => (0 : Fin 1))
    simpa only [prod_const, card_univ, Fintype.card_fin] using h1
  obtain ⟨h1, -, h3⟩ := h _ (by fun_prop) hb
  have hm : Measurable fun y : Fin 1 → ℝ => y 0 := by fun_prop
  have hs : Measurable fun y : ℝ => y ^ k := by fun_prop
  refine ⟨(integrable_map_measure hs.aestronglyMeasurable hm.aemeasurable).2 h1, ?_⟩
  rw [scalingLaw₁, integral_map hm.aemeasurable hs.aestronglyMeasurable]
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact integral_map (measurable_family hR fun _ => hf).aemeasurable (by fun_prop : Measurable fun y : Fin 1 → ℝ => y 0 ^ k).aestronglyMeasurable

theorem scalingLimitNotGaussian_of (h1 : Phi44Eps.ScalingLimitExists.Stmt) (_h2 : Phi44Eps.RescaledSecondMoment.Stmt) (_h3 : Phi44Eps.FixedPointCumulants.Stmt) (_h4 : Phi44Eps.FixedShapeLeading.Stmt)
    (_h5 : Phi44Eps.FixedPointData.Stmt) (_h6 : Phi44Eps.LimitCovariance.Stmt) : Phi44Eps.ScalingLimitNotGaussian.Stmt := by
  obtain ⟨ε₁, hε₁, H1⟩ := h1
  obtain ⟨R₀, -, HB⟩ := criticalTwoPoint
  obtain ⟨c, C, ε₂, hc, -, hε₂, HB⟩ := HB R₀ le_rfl
  obtain ⟨R₁, -, HA⟩ := lateRunningCoupling
  obtain ⟨C', ε₃, hC', hε₃, HA⟩ := HA R₁ le_rfl
  refine ⟨c, min (min ε₁ ε₂) (min (min ε₃ (1 / 5)) C'⁻¹), hc, by positivity, fun ε h0 hlt f hf hf0 hf1 => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ (ε < ε₃ ∧ ε < 1 / 5) ∧ ε < C'⁻¹ := by simpa only [lt_min_iff] using hlt
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, e4.le⟩
  have hconv := (H1 ε h0 e1).2.1 1 one_pos 1 (fun _ => f) fun _ => hf
  have hpow := tendsto_power hf hconv
  obtain ⟨a, ha, hfa, -⟩ := test_bounds hf
  have hmean (R : ℝ) (hR : 1 ≤ R) : ∫ φ, rescaledField ε R f φ ∂criticalLaw ε 1 = 0 := mean_eq_zero (critical_flip hε one_pos) hR hf
  refine ⟨(hpow 4).1, ?_, ?_⟩
  · have h2 := (hpow 1).2
    simp only [pow_one] at h2
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hmean R hR).symm
  · refine ge_of_tendsto ((((hpow 2).2.pow 2).const_mul 3).sub (hpow 4).2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C * R₀), eventually_ge_atTop (lateLengthWith 2 R₁ ε 1)] with R hR hR' hR''
    rw [← neg_cumulant_eq (rescaledField_continuous hR hf).measurable (hmean R hR)]
    refine le_trans ?_ (blockQuartic_le_cumulant (critical_expMoments hε (one_pos : 0 < (1 : ℝ≥0∞))) (fun x => (critical_cumulants hε one_pos x).1) ha (one_pos.trans_le hR) hfa hf0 hf1)
    rw [TheoremB.blockQuartic_moments (critical_flip hε one_pos)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) ((HB ε h0 e2 1 one_pos).2.2 R hR').2.2.1
    have h3 := (abs_le.1 ((HA ε h0 e3 1 one_pos).2 R hR'').2).1
    have h4 : C' * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left e5.le hC'.le
      rwa [mul_inv_cancel₀ hC'.ne'] at this
    have h5 : 3 ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2
    have h6 : C' * ε ^ 2 ≤ ε := by nlinarith
    have h7 : 2 * ε ≤ 2 * Real.pi ^ 2 / 9 * ε := mul_le_mul_of_nonneg_right (by linarith) h0.le
    linarith

end Phi44Eps.Proofs
