module

public import Phi44.Proofs.S1314.LocalApprox.ScalarLaplace
public import Phi44.Proofs.S1314.LocalApprox.Conditional
import Phi44.Proofs.S1314.KTorus.FlowIntegration
import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Phi44.Proofs.S1314.LocalApprox.Coupling

/-!
The scalar identity of paper lines 4979–4981, paired with a test of the
starting field and written using the canonical conditional transition mean.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra KTorus

variable {L : ℕ} [NeZero L]

/-- The Brownian transition mean of the unnormalized zero wave. -/
@[expose] public def torusSpinMean (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) (a : TorusE L) : ℝ :=
  ∫ w, spinSum (torusPath m g hg t a w) ∂Wiener.wienerMeasure (TorusSite L)

private theorem spinSum_apply (a : TorusE L) : spinSum a = ∑ x, a x := by
  simp only [spinSum, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply]

private theorem wave_zero_spinSum (a : TorusField L) :
    wave 0 a = ((L : ℂ) ^ 2)⁻¹ * (spinSum (WithLp.toLp 2 a) : ℂ) := by
  simp only [spinSum_apply, wave, waveCoeff, wavePhase, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_sum,
    Finset.mul_sum]

private theorem torusSpinSum_memLp (m g : ℝ) (hg : 0 < g) :
    MemLp (spinSum (L := L)) 2 (HelfferSjostrand.gibbs (torusPot L m g)) := by
  rw [gibbs_torusPot, memLp_map_measure_iff (spinSum (L := L)).continuous.aestronglyMeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  have h (x : TorusSite L) : MemLp (fun a : TorusField L => a x) 2 (torusGibbs L m g) := by
    simpa only [pow_one] using S12Exist.torusPower_memLp m g hg (Bridge.torus_density m g hg) x 1
  have hh : MemLp (fun a : TorusField L => ∑ x, a x) 2 (torusGibbs L m g) :=
    memLp_finsetSum Finset.univ (fun x _ => h x)
  change MemLp (fun a : TorusField L => spinSum (WithLp.toLp 2 a)) 2 (torusGibbs L m g)
  simpa only [spinSum_apply, WithLp.ofLp_toLp] using hh

private theorem torusSpinMean_pair
    (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {f : TorusField L → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 (torusGibbs L m g)) (t : ℝ≥0) :
    torusTimePair φ P (wave 0) f t =
      ((L : ℂ) ^ 2)⁻¹ * (∫ a, f (WithLp.ofLp a) * torusSpinMean m g hg.le t a
        ∂HelfferSjostrand.gibbs (torusPot L m g) : ℝ) := by
  let μ := HelfferSjostrand.gibbs (torusPot L m g)
  let W := Wiener.wienerMeasure (TorusSite L)
  let Z (ω : Ω) : TorusE L × Wiener.WienerPath (TorusSite L) :=
    (WithLp.toLp 2 (φ 0 ω), driverPath m g φ ω)
  let F (a : TorusE L) := f (WithLp.ofLp a)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  have hZm : AEMeasurable Z P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable).prodMk
      (aemeasurable_driverPath hsol)
  have hZlaw : HasLaw Z (μ.prod W) P := ⟨hZm, by
    rw [show P.map Z = _ from map_initial_driverPath hsol, ← gibbs_torusPot m g]⟩
  let Y (p : TorusE L × Wiener.WienerPath (TorusSite L)) := torusPath m g hg.le t p.1 p.2
  have hYm : Measurable Y := (continuous_torusPath m g hg.le t).measurable
  let U (p : TorusE L × Wiener.WienerPath (TorusSite L)) := F p.1 * spinSum (Y p)
  have hUm : Measurable U := (hf.comp (PiLp.continuous_ofLp 2 _).measurable |>.comp measurable_fst).fun_mul
    ((spinSum (L := L)).continuous.measurable.comp hYm)
  have hUeq : U ∘ Z =ᵐ[P] fun ω => f (φ 0 ω) * spinSum (WithLp.toLp 2 (φ t ω)) := by
    filter_upwards [hsol.continuous] with ω hw
    exact congrArg (fun z => f (φ 0 ω) * spinSum z)
      (toLp_eq_gradientDiffusionPath (m := m) hg.le hw t).symm
  have hLaw := (hstation L m g hg Ω P ξ φ hsol).1
  have hS : MemLp (fun z : TorusField L => spinSum (WithLp.toLp 2 z)) 2 (torusGibbs L m g) := by
    have hh := torusSpinSum_memLp (L := L) m g hg
    rw [gibbs_torusPot, memLp_map_measure_iff (spinSum (L := L)).continuous.aestronglyMeasurable
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable] at hh
    exact hh
  have hU : Integrable U (μ.prod W) := by
    rw [← hZlaw.map_eq, integrable_map_measure hUm.aestronglyMeasurable hZm]
    have hi : Integrable (fun ω => f (φ 0 ω) * spinSum (WithLp.toLp 2 (φ t ω))) P :=
      ((hLaw 0 le_rfl).memLp_comp hf₂).integrable_mul ((hLaw t t.2).memLp_comp hS)
    exact hi.congr hUeq.symm
  have hrev := torus_pairing_reverse hstation hg hsol t.2 f
    (fun z => spinSum (WithLp.toLp 2 z)) hf
    ((spinSum (L := L)).continuous.measurable.comp (PiLp.continuous_toLp 2 _).measurable)
  unfold torusTimePair
  simp_rw [wave_zero_spinSum, mul_assoc, ← Complex.ofReal_mul]
  rw [integral_const_mul, integral_complex_ofReal]
  congr 2
  simp_rw [mul_comm (spinSum _)]
  refine hrev.trans ((integral_congr_ae hUeq.symm).trans ?_)
  rw [hZlaw.integral_comp hUm.aestronglyMeasurable, integral_prod U hU]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  simp only [U, F, Y, W, torusSpinMean, integral_const_mul]

/-- The screened scalar response tested against (f) equals the Laplace
transform of the conditional transition mean of the zero-mode spin sum. -/
public theorem response_spinMean_laplace_pair
    (hstation : TorusLangevinStationaryReversible.Stmt) (hOne : OneFormIdentity.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {R A : ℝ} (hR : 0 < R) {Z G}
    (hZ : IsResponse (torusGibbs L m g) (wave 0) (waveCoeff 0) R A Z G)
    {f : TorusField L → ℝ} (hf : Continuous f) (hf₂ : MemLp f 2 (torusGibbs L m g)) :
    let μ := HelfferSjostrand.gibbs (torusPot L m g)
    (∫ t in Ioi (0 : ℝ), Real.exp (-((R ^ 2)⁻¹) * t) *
      (∫ a, f (WithLp.ofLp a) * torusSpinMean m g hg.le t.toNNReal a ∂μ) : ℝ) =
      (L : ℂ) ^ 2 * (torusTimePair φ P Z f 0 / (A : ℂ)) := by
  dsimp only
  have h := response_laplace_pair hstation hOne hg hsol hR 0 hZ hf hf₂
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      torusTimePair φ P (wave 0) f t =
        ((L : ℂ) ^ 2)⁻¹ * (∫ a, f (WithLp.ofLp a) * torusSpinMean m g hg.le t.toNNReal a
          ∂HelfferSjostrand.gibbs (torusPot L m g) : ℝ) := by
    have hh := torusSpinMean_pair hstation hg hsol hf.measurable hf₂ t.toNNReal
    rwa [Real.coe_toNNReal _ ht.le] at hh
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
    congrArg (fun z : ℂ => (Real.exp (-((R ^ 2)⁻¹) * t) : ℂ) * z) (he t ht))] at h
  simp_rw [mul_left_comm (↑(Real.exp _) : ℂ), ← Complex.ofReal_mul] at h
  rw [integral_const_mul, integral_complex_ofReal] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (NeZero.ne L))), one_mul]

end Phi44.Proofs.LocalApprox
