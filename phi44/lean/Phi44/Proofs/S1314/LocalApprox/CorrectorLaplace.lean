module

public import Phi44.Statements.S1314.Columns
public import Phi44.Proofs.S1314.LocalApprox.TransitionDerivative
import Phi44.Proofs.S1314.LocalApprox.Tail
import Phi44.Proofs.S1314.Bridge.Intertwine
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
The corrector representation at paper line 4979 and a cutoff bound.
The cutoff tail is dominated by the corrector at half the screening rate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L]

/-- At the origin, the corrector is the normalized screened integral of
the mean first variation. Its sitewise (L^2) norm is at most one. -/
public theorem corrector_origin_laplace
    (hwalk : WalkBounds.Stmt) (hkernel : KernelTorus.Stmt)
    (hbridge : CorrectorResponseBridge.Stmt)
    (hstation : TorusLangevinStationaryReversible.Stmt) (hOne : OneFormIdentity.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {R : ℝ} (hR : 0 < R) {N GN}
    (hN : IsCorrector (torusGibbs L m g) m g R N GN) :
    let μ := torusGibbs L m g
    let s := (R ^ 2)⁻¹
    eLpNorm (fun a => N a 0) 2 μ ≤ 1 ∧
    ∀ᵐ a ∂μ, N a 0 = ((s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      torusWalkAverage m g hg.le t.toNNReal (WithLp.toLp 2 a) : ℝ) : ℂ) := by
  let μ := torusGibbs L m g
  let s := (R ^ 2)⁻¹
  let A := (torusDynSymbol φ P R 0).re
  obtain ⟨Z, G, hZ⟩ := ((hkernel L m g hg Ω P ξ φ hsol).2.2.2.2.2 R hR 0).2.2.2.2.2.2.2
  obtain ⟨hA, hident⟩ := hbridge L m g hg R hR A Z G hZ N GN hN
  have hn := (hident 0).2.2
  have hnorm : eLpNorm (fun a => N a 0) 2 μ ≤ 1 := by
    have hm := (hN.2.2.1 0).1.1
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hn' : (∫ a, ‖N a 0‖ ^ 2 ∂μ) ≤ 1 :=
      hn.trans (inv_le_one_of_one_le₀ hA)
    have hpos : 0 ≤ (∫ a, ‖N a 0‖ ^ 2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
    have hpow := Real.rpow_le_rpow hpos hn' (by positivity : 0 ≤ (2 : ℝ)⁻¹)
    rw [Real.one_rpow] at hpow
    simpa only [ENNReal.ofReal_one, one_div, μ] using ENNReal.ofReal_le_ofReal hpow
  refine ⟨hnorm, ?_⟩
  have hh := response_origin_gradient_laplace hwalk hkernel hstation hOne hg hsol hR hZ
  filter_upwards [(hident 0).1, hh] with a ha hb
  rw [Complex.ofReal_mul, hb, ← mul_div_assoc, ha]
  change N a 0 = (s : ℂ) * (((R ^ 2 * A : ℝ) : ℂ) * N a 0 / (A : ℂ))
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.1.ne'
  push_cast [s]
  field_simp

/-- A time cutoff in the corrector representation, estimated using the
corrector at the length (sqrt{2},R). -/
public theorem corrector_origin_time_cutoff
    (hwalk : WalkBounds.Stmt) (hkernel : KernelTorus.Stmt)
    (hbridge : CorrectorResponseBridge.Stmt) (hres : HResolventExistsUnique.Stmt)
    (hstation : TorusLangevinStationaryReversible.Stmt) (hOne : OneFormIdentity.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {N GN}
    (hN : IsCorrector (torusGibbs L m g) m g R N GN) :
    let μ := torusGibbs L m g
    let s := (R ^ 2)⁻¹
    eLpNorm (fun a => N a 0 - ((s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) *
      torusWalkAverage m g hg.le t.toNNReal (WithLp.toLp 2 a) : ℝ) : ℂ)) 2 μ ≤
      ENNReal.ofReal (2 * Real.exp (-(s / 2) * T)) := by
  let μ := torusGibbs L m g
  let s := (R ^ 2)⁻¹
  let r := Real.sqrt 2 * R
  let F (a : TorusField L) (t : ℝ) := torusWalkAverage m g hg.le t.toNNReal (WithLp.toLp 2 a)
  let : IsProbabilityMeasure μ := (Bridge.torus_density m g hg).isProbabilityMeasure
  have hs : 0 < s := by dsimp only [s]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have he : (r ^ 2)⁻¹ = s / 2 := by
    dsimp only [r, s]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  obtain ⟨K, GK, hK⟩ := (hres L m g hg r hr (fun _ _ => 1) (fun _ => memLp_const _)).1
  obtain ⟨_, hEq⟩ := corrector_origin_laplace hwalk hkernel hbridge hstation hOne hg hsol hR hN
  obtain ⟨hNorm, hEq'⟩ := corrector_origin_laplace hwalk hkernel hbridge hstation hOne hg hsol hr hK
  dsimp only at hEq hEq'
  rw [he] at hEq'
  have heμ : MeasurePreserving (WithLp.toLp 2 : TorusField L → TorusE L) μ
      (HelfferSjostrand.gibbs (torusPot L m g)) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, (gibbs_torusPot m g).symm⟩
  have hi := heμ.quasiMeasurePreserving.tendsto_ae.eventually (torusWalkAverage_screen_integrable_ae hwalk hkernel hstation hg hsol hs)
  have hi' := heμ.quasiMeasurePreserving.tendsto_ae.eventually (torusWalkAverage_screen_integrable_ae hwalk hkernel hstation hg hsol
    (half_pos hs))
  have hnon (a : TorusField L) (t : ℝ) : 0 ≤ F a t :=
    integral_nonneg fun w => (torusWalkMass_nonneg_le hwalk m g hg.le _ w t.toNNReal).1
  have hp : ∀ᵐ a ∂μ, ‖N a 0 - ((s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * F a t : ℝ) : ℂ)‖ ≤
      (2 * Real.exp (-(s / 2) * T)) * ‖K a 0‖ := by
    filter_upwards [hEq, hEq', hi, hi'] with a ha ha' hia hia'
    have hh := (firstVariation_tail_le hs hT (fun t _ => hnon a t) hia').2
    have hsplit : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * F a t) =
        (∫ t in (0 : ℝ)..T, Real.exp (-s * t) * F a t) +
        (∫ t in Ioi T, Real.exp (-s * t) * F a t) := by
      rw [intervalIntegral.integral_of_le hT, ← setIntegral_union
        Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hia.mono_set Ioc_subset_Ioi_self) (hia.mono_set (Ioi_subset_Ioi hT)), Ioc_union_Ioi_eq_Ioi hT]
    rw [ha, ha', ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
    change |(s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * F a t) -
      (s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * F a t)| ≤ _
    rw [hsplit, mul_add, add_sub_cancel_left, abs_of_nonneg
      (mul_nonneg hs.le (setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (Real.exp_nonneg _) (hnon a t)))]
    exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hm : AEStronglyMeasurable (fun a => N a 0 -
      ((s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * F a t : ℝ) : ℂ)) μ := by
    have h := torusWalkAverage_screen_integrable_prod hwalk hkernel hstation hg hsol hs
    have hh := MeasurePreserving.integrable_comp_of_integrable
      ((MeasurePreserving.id (volume.restrict (Ioi (0 : ℝ)))).prod heμ) h
    have hel : Integrable (Function.uncurry fun t a => Real.exp (-s * t) * F a t)
        ((volume.restrict (Ioc 0 T)).prod μ) :=
      hh.mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume Ioc_subset_Ioi_self) le_rfl)
    simp_rw [intervalIntegral.integral_of_le hT]
    exact (hN.2.2.1 0).1.1.aestronglyMeasurable.sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hel.integral_prod_right.aestronglyMeasurable)
  have hc := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hp 2).trans
    (mul_le_mul_right hNorm (ENNReal.ofReal (2 * Real.exp (-(s / 2) * T))))
  simpa only [mul_one] using hc

end Phi44.Proofs.LocalApprox
