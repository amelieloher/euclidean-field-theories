module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Proofs.S12.Bochner.CompactGraph
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.KernelFlow
public import Phi44.Proofs.S1314.TorusRev.Potential
import Phi44.Proofs.S1314.KTorus.GeneratorCoordinates
import Phi44.Proofs.S1314.KTorus.CorrelationDerivative
import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.CompactEvolution
import Phi44.Proofs.S12.Exist.GibbsData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Compact tests in the weak evolution equation for the finite torus. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace Phi44.Proofs.KTorus

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {φ : ℝ → Ω → TorusField L}

noncomputable def torusTimePair (φ : ℝ → Ω → TorusField L) (P : Measure Ω)
    (u : TorusField L → ℂ) (f : TorusField L → ℝ) (s : ℝ) : ℂ :=
  ∫ w₀, u (φ 0 w₀) * (f (φ s w₀) : ℂ) ∂P

theorem torusTimePair_continuous {μ : Measure (TorusField L)}
    (hLaw : ∀ t ≥ 0, HasLaw (φ t) μ P)
    (hPath : ∀ᵐ w₀ ∂P, ∀ x, ContinuousOn (fun t => φ t w₀ x) (Ici 0))
    {u : TorusField L → ℂ} (hu : MemLp u 2 μ) {f : TorusField L → ℝ}
    (hf : Continuous f) (hf₂ : MemLp f 2 μ) :
    ContinuousOn (torusTimePair φ P u f) (Ici 0) := by
  have hu₀ := (hLaw 0 le_rfl).memLp_comp hu
  have hr := stationary_pairing_continuous hLaw hPath hf hf₂
    (Complex.reCLM.comp_memLp' hu₀)
  have hi := stationary_pairing_continuous hLaw hPath hf hf₂
    (Complex.imCLM.comp_memLp' hu₀)
  refine (Complex.continuous_ofReal.comp_continuousOn hr |>.add
    ((continuousOn_const : ContinuousOn (fun _ : ℝ => Complex.I) (Ici 0)).mul
      (Complex.continuous_ofReal.comp_continuousOn hi))).congr ?_
  intro s hs
  have hp := hu₀.integrable_mul (Complex.ofRealCLM.comp_memLp' ((hLaw s hs).memLp_comp hf₂))
  have hp' : Integrable (fun w₀ => u (φ 0 w₀) * (f (φ s w₀) : ℂ)) P :=
    hp.congr (ae_of_all _ fun _ => Pi.mul_apply ..)
  have hre : (torusTimePair φ P u f s).re =
      ∫ w₀, (u (φ 0 w₀) * (f (φ s w₀) : ℂ)).re ∂P := (integral_re (𝕜 := ℂ) hp').symm
  have him : (torusTimePair φ P u f s).im =
      ∫ w₀, (u (φ 0 w₀) * (f (φ s w₀) : ℂ)).im ∂P := (integral_im (𝕜 := ℂ) hp').symm
  apply Complex.ext
  · rw [hre]
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.reCLM_apply]
  · rw [him]
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero,
      one_mul, zero_add, Complex.imCLM_apply]

private theorem integral_transition_pair {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {u : TorusField L → ℝ} (hu : Integrable u (torusGibbs L m g))
    {f : TorusField L → ℝ} (hf : SemigroupC1b (f ∘ WithLp.ofLp (p := 2))) (t : ℝ≥0) :
    (∫ w₀, u (φ 0 w₀) * f (φ t w₀) ∂P) =
      ∫ a, u (WithLp.ofLp a) * gradientBrownianAverage (torusPot L m g)
        (contDiff_torusPot m g) (-m) (torusPot_hess m g hg.le) t (f ∘ WithLp.ofLp)
        hf.gradientBrownian_integrable a ∂HelfferSjostrand.gibbs (torusPot L m g) := by
  let Ψ := torusPot L m g
  let H := contDiff_torusPot (L := L) m g
  let K := torusPot_hess (L := L) m g hg.le
  let ν := HelfferSjostrand.gibbs Ψ
  let W := Wiener.wienerMeasure (TorusSite L)
  let Z (w₀ : Ω) : TorusE L × Wiener.WienerPath (TorusSite L) :=
    (WithLp.toLp 2 (φ 0 w₀), driverPath m g φ w₀)
  let X (z : TorusE L × Wiener.WienerPath (TorusSite L)) :=
    gradientDiffusionPath Ψ H (-m) K z.1 (Real.sqrt 2 • z.2) t
  have hW : IsProbabilityMeasure W := by dsimp [W]; infer_instance
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  have : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have hZm : AEMeasurable Z P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable).prodMk
      (aemeasurable_driverPath hsol)
  have hZlaw : HasLaw Z (ν.prod W) P := ⟨hZm, by
    rw [show P.map Z = _ from map_initial_driverPath hsol, ← gibbs_torusPot m g]⟩
  have hX : Continuous X :=
    (continuous_gradientDiffusionPath_eval Ψ H (-m) K t).comp
      (f := fun p : TorusE L × Wiener.WienerPath (TorusSite L) => (p.1, Real.sqrt 2 • p.2))
      (continuous_fst.prodMk ((continuous_const_smul (Real.sqrt 2)).comp continuous_snd))
  let a (z : TorusE L) := u (WithLp.ofLp z)
  have ha : Integrable a ν := by
    rw [show ν = _ from gibbs_torusPot m g, integrable_map_measure]
    · exact hu
    · have hmp : (torusGibbs L m g).map (WithLp.toLp 2) = ν := (gibbs_torusPot m g).symm
      rw [hmp]
      have hback : MeasurePreserving (WithLp.ofLp : TorusE L → TorusField L) ν (torusGibbs L m g) := by
        refine ⟨(PiLp.continuous_ofLp 2 _).measurable, ?_⟩
        rw [← hmp, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
          (PiLp.continuous_toLp 2 _).measurable]
        exact Measure.map_id
      exact (hback.integrable_comp_of_integrable hu).aestronglyMeasurable
    · exact (PiLp.continuous_toLp 2 _).measurable.aemeasurable
  let A (z : TorusE L × Wiener.WienerPath (TorusSite L)) := a z.1 * (f ∘ WithLp.ofLp) (X z)
  have hAeq : A ∘ Z =ᵐ[P] fun w₀ => u (φ 0 w₀) * f (φ t w₀) := by
    filter_upwards [hsol.continuous] with w₀ hw
    exact congrArg (fun z : TorusE L => u (φ 0 w₀) * f (WithLp.ofLp z))
      (toLp_eq_gradientDiffusionPath (m := m) hg.le hw t).symm
  obtain ⟨C, hC⟩ := hf.bounded
  have hA : Integrable A (ν.prod W) := by
    have hi := (measurePreserving_fst (μ := ν) (ν := W)).integrable_comp_of_integrable ha
    refine (hi.norm.const_mul C).mono' (hi.aestronglyMeasurable.mul
      ((hf.contDiff.continuous.comp hX).aestronglyMeasurable)) ?_
    exact ae_of_all _ fun z => by
      change ‖a z.1 * (f ∘ WithLp.ofLp) (X z)‖ ≤ C * ‖a z.1‖
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  rw [← integral_congr_ae hAeq, hZlaw.integral_comp hA.aestronglyMeasurable, integral_prod (μ := ν) (ν := W) A hA]
  apply integral_congr_ae
  filter_upwards with a₀
  change (∫ w, a a₀ * (f ∘ WithLp.ofLp) (X (a₀, w)) ∂W) = _
  have hm : AEMeasurable (fun w => X (a₀, w)) W :=
    (hX.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  rw [integral_const_mul, gradientBrownianAverage, gradientBrownianKernel_apply,
    integral_map hm hf.contDiff.continuous.aestronglyMeasurable]

theorem torusTimePair_compact_evolution {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (hstat : TorusLangevinStationaryReversible.Stmt)
    {u : TorusField L → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    {f : TorusField L → ℝ} (hf : SemigroupC1b (f ∘ WithLp.ofLp (p := 2)))
    (fL : MemLp f 2 (torusGibbs L m g)) (t : ℝ≥0) :
    torusTimePair φ P u f t - torusTimePair φ P u f 0 =
      ∫ s in 0..(t : ℝ), torusTimePair φ P (Bochner.generator (gibbsEnergy L m g) u) f s := by
  let Ψ := torusPot L m g
  let μ := torusGibbs L m g
  have : IsProbabilityMeasure μ := hsol.initial_law.isProbabilityMeasure_iff.1 inferInstance
  let E : TorusE L ≃L[ℝ] TorusField L := PiLp.continuousLinearEquiv 2 ℝ _
  let b := Bochner.generator (gibbsEnergy L m g) u
  have hb : MemLp b 2 μ := Bochner.generator_memLp (S12Exist.smoothEnergy m g) hu huc
  have hfcont : Continuous f := hf.contDiff.continuous.comp (PiLp.continuous_toLp 2 _)
  have hLaw := (hstat L m g hg Ω P ξ φ hsol).1
  have hC := torusTimePair_continuous hLaw hsol.continuous hb hfcont fL
  have ht : (0 : ℝ) ≤ t := t.2
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ Ici 0 := (uIcc_of_le ht).symm ▸ Icc_subset_Ici_self
  have hI : IntervalIntegrable (torusTimePair φ P b f) volume 0 t :=
    (hC.mono hsub).intervalIntegrable
  have proj (D : ℂ →L[ℝ] ℝ) (hD : ∀ (z : ℂ) (r : ℝ), D (z * (r : ℂ)) = D z * r) :
      D (torusTimePair φ P u f t - torusTimePair φ P u f 0) =
        D (∫ s in 0..(t : ℝ), torusTimePair φ P b f s) := by
    let a := D ∘ u
    let a' := D ∘ b
    have huc' : HasCompactSupport a := huc.comp_left D.map_zero
    have hua : ContDiff ℝ ∞ a := D.contDiff.comp hu
    have hb' : Integrable a' μ := (D.comp_memLp' hb).integrable (by norm_num)
    have ha' : Integrable a μ := hua.continuous.integrable_of_hasCompactSupport huc'
    have hProj {u' : TorusField L → ℂ} (hu' : MemLp u' 2 μ) (s : ℝ) (hs : 0 ≤ s) :
        D (torusTimePair φ P u' f s) = ∫ w₀, D (u' (φ 0 w₀)) * f (φ s w₀) ∂P := by
      have hh := ((hLaw 0 le_rfl).memLp_comp hu').integrable_mul
        (Complex.ofRealCLM.comp_memLp' ((hLaw s hs).memLp_comp fL))
      have hh' : Integrable (fun w₀ => u' (φ 0 w₀) * (f (φ s w₀) : ℂ)) P :=
        hh.congr (ae_of_all _ fun _ => Pi.mul_apply ..)
      rw [torusTimePair, ← D.integral_comp_comm hh']
      exact integral_congr_ae (ae_of_all _ fun w₀ => hD _ _)
    have hA (s : ℝ≥0) := integral_transition_pair hg hsol ha' hf s
    have hB (s : ℝ≥0) := integral_transition_pair hg hsol hb' hf s
    have hGen (x : TorusE L) :
        HelfferSjostrand.generator Ψ (a ∘ WithLp.ofLp) x = a' (WithLp.ofLp x) := by
      change HelfferSjostrand.generator Ψ (D ∘ (u ∘ WithLp.ofLp)) x = _
      have hU : ContDiff ℝ 2 (u ∘ WithLp.ofLp (p := 2)) := (hu.of_le (by simp)).comp E.contDiff
      rw [generator_compCLM D Ψ hU, generator_ofLp m g hu]
      rfl
    have hTest : ContDiff ℝ 2 (a ∘ WithLp.ofLp) := (hua.of_le (by simp)).comp E.contDiff
    have hcTest : HasCompactSupport (a ∘ WithLp.ofLp) := huc'.comp_homeomorph E.toHomeomorph
    have hE := semigroupBrownian_compact_evolution Ψ (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg.le) hf hTest hcTest t
    rw [map_sub, hProj (hu.continuous.memLp_of_hasCompactSupport huc) t t.2,
      hProj (hu.continuous.memLp_of_hasCompactSupport huc) 0 le_rfl,
      ← D.intervalIntegral_comp_comm hI]
    change (∫ w₀, a (φ 0 w₀) * f (φ t w₀) ∂P) -
      (∫ w₀, a (φ 0 w₀) * f (φ 0 w₀) ∂P) = _
    rw [hA t]
    have hstart : (∫ w₀, a (φ 0 w₀) * f (φ 0 w₀) ∂P) =
        ∫ x, a (WithLp.ofLp x) * (f ∘ WithLp.ofLp) x ∂HelfferSjostrand.gibbs Ψ := by
      have hμ : HasLaw (fun w₀ => WithLp.toLp 2 (φ 0 w₀)) (HelfferSjostrand.gibbs Ψ) P :=
        HasLaw.fun_comp ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable,
          (gibbs_torusPot m g).symm⟩ hsol.initial_law
      exact hμ.integral_comp (((hua.continuous.comp (PiLp.continuous_ofLp 2 _)).mul
        hf.contDiff.continuous).aestronglyMeasurable)
    change _ - (∫ w₀, a (φ 0 w₀) * f (φ 0 w₀) ∂P) = _
    rw [hstart]
    refine hE.trans ?_
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    have he := hB s.toNNReal
    rw [Real.coe_toNNReal _ hs.1] at he
    change _ = D (torusTimePair φ P b f s)
    rw [hProj hb s hs.1]
    change _ = ∫ w₀, a' (φ 0 w₀) * f (φ s w₀) ∂P
    simp_rw [hGen]
    exact he.symm
  apply Complex.ext
  · exact proj Complex.reCLM (fun z r => by
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero])
  · exact proj Complex.imCLM (fun z r => by
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add])

end Phi44.Proofs.KTorus
