module

public import Phi44.Proofs.S1314.LocalApprox.TransitionMean
public import Phi44.Proofs.S1314.LocalApprox.MeanMass
import Phi44.Proofs.S1314.LocalApprox.Coupling
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.OneForm.Smooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
The initial-spin derivative of the conditional transition mean in paper
line 4981, paired with a compactly supported test under the Gibbs law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ContDiff

namespace Phi44.Proofs.LocalApprox

open TorusRev TorusRev.Infra KTorus

variable {L : ℕ} [NeZero L]

private theorem spinSum_integrable (m g : ℝ) (hg : 0 < g) :
    Integrable (spinSum (L := L)) (HelfferSjostrand.gibbs (torusPot L m g)) := by
  let : IsProbabilityMeasure (torusGibbs L m g) := (Bridge.torus_density m g hg).isProbabilityMeasure
  let S (a : TorusField L) : ℝ := ∑ x, a x
  have h (x : TorusSite L) : Integrable (fun a : TorusField L => a x) (torusGibbs L m g) := by
    have := (S12Exist.torusPower_memLp m g hg (Bridge.torus_density m g hg) x 1).integrable
      (by norm_num)
    simpa only [pow_one] using this
  rw [gibbs_torusPot, integrable_map_measure (spinSum (L := L)).continuous.aestronglyMeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  have he : (spinSum (L := L)) ∘ WithLp.toLp 2 = S := by
    funext a
    simp only [spinSum, Function.comp_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, S]
  rw [he]
  exact integrable_finsetSum _ fun x _ => h x

/-- The spatial test identity corresponding to the conditional first variation.
The test is differentiated using the Gibbs adjoint. -/
public theorem torusSpinMean_weak_initial_derivative (hwalk : WalkBounds.Stmt)
    (m g : ℝ) (hg : 0 < g) (t : ℝ≥0)
    (ψ : TorusField L → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    let H := gibbsEnergy L m g
    let μ := torusGibbs L m g
    (∫ a, torusSpinMean m g hg.le t (WithLp.toLp 2 a) *
      (partialAt ψ 0 a - sitePartial 0 H a * ψ a) ∂μ) =
      -(∫ a, torusWalkAverage m g hg.le t (WithLp.toLp 2 a) * ψ a ∂μ) := by
  let H := gibbsEnergy L m g
  let μ := torusGibbs L m g
  let W := Wiener.wienerMeasure (TorusSite L)
  let S (a : TorusField L) := torusSpinMean m g hg.le t (WithLp.toLp 2 a)
  let U (a : TorusField L) := torusWalkAverage m g hg.le t (WithLp.toLp 2 a)
  let w (a : TorusField L) := Real.exp (-H a)
  let ψw (a : TorusField L) := w a * ψ a
  let D (a : TorusField L) := partialAt ψ 0 a - sitePartial 0 H a * ψ a
  let μE := HelfferSjostrand.gibbs (torusPot L m g)
  let : IsProbabilityMeasure μE := isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  let : IsProbabilityMeasure μ := (Bridge.torus_density m g hg).isProbabilityMeasure
  have hH := S12Exist.smoothEnergy (L := L) m g
  have hw : ContDiff ℝ ∞ w := hH.neg.exp
  have hψw : ContDiff ℝ ∞ ψw := hw.mul hψ
  have hwZ := integrable_exp_neg_gibbsEnergy (L := L) m g hg
  have he₁ (a : TorusField L) : partialAt w 0 a = - (w a * sitePartial 0 H a) := by
    have hd := ((hH.differentiable (by simp) a).hasFDerivAt.neg).exp
    change fderiv ℝ w a (Pi.single 0 1) = _
    rw [show fderiv ℝ w a = _ from hd.fderiv, smul_apply, neg_apply, smul_eq_mul, mul_neg]
    rfl
  have he₂ (a : TorusField L) : partialAt ψw 0 a = w a * D a := by
    have hd := ((hw.differentiable (by simp) a).hasFDerivAt.mul
      (hψ.differentiable (by simp) a).hasFDerivAt)
    have hh := congrArg (fun A : TorusField L →L[ℝ] ℝ => A (Pi.single 0 1)) hd.fderiv
    change partialAt ψw 0 a = _ at hh
    simp only [add_apply, smul_apply, smul_eq_mul] at hh
    rw [hh]
    have h := he₁ a
    unfold partialAt at h
    rw [h]
    dsimp only [D, partialAt]
    ring
  have hD₁ : Continuous D := (OneForm.smoothPartial hψ 0).continuous.sub
      ((OneForm.smoothPartial hH 0).continuous.mul hψ.continuous)
  have hD₂ : HasCompactSupport D := (OneForm.compactPartial hcψ 0).sub hcψ.mul_left
  have hS : Integrable S μ := by
    let P (p : TorusE L × Wiener.WienerPath (TorusSite L)) := spinSum (torusPath m g hg.le t p.1 p.2)
    have hp : Integrable P (μE.prod W) := by
      have hh := spinSum_integrable (L := L) m g hg
      rw [← torusPath_product_law (L := L) m g hg t] at hh
      exact hh.comp_aemeasurable (continuous_torusPath m g hg.le t).measurable.aemeasurable
    have hs : Integrable (torusSpinMean m g hg.le t : TorusE L → ℝ) μE := hp.integral_prod_left
    rw [show μE = _ from gibbs_torusPot m g] at hs
    exact hs.comp_measurable (PiLp.continuous_toLp 2 _).measurable
  have hU : Integrable U μ := by
    have hm := measurable_torusWalkMass_uncurry (L := L) m g hg.le t
    have hm' : Measurable U := (hm.stronglyMeasurable.integral_prod_right'.measurable).comp
      (PiLp.continuous_toLp 2 _).measurable
    refine (integrable_const (Real.exp (|m| * (t : ℝ)))).mono' hm'.aestronglyMeasurable ?_
    refine ae_of_all _ fun a => ?_
    have hb (v : Wiener.WienerPath (TorusSite L)) :
        ‖torusWalkMass m g hg.le t (WithLp.toLp 2 a) v‖ ≤ Real.exp (|m| * (t : ℝ)) := by
      have h := torusWalkMass_nonneg_le hwalk m g hg.le (WithLp.toLp 2 a) v t
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    simpa only [U, torusWalkAverage, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := W) (ae_of_all _ hb)
  have hmult {F P : TorusField L → ℝ} (hF : Integrable F μ) (hP : Continuous P)
      (hPc : HasCompactSupport P) : Integrable (fun z => F z * P z) μ := by
    obtain ⟨B, hB⟩ := hPc.exists_bound_of_continuous hP
    exact hF.mul_bdd hP.aestronglyMeasurable (ae_of_all _ hB)
  have hUD := (integrable_tilted_iff hwZ (fun a => U a * ψ a)).1 (hmult hU hψ.continuous hcψ)
  have hSD := (integrable_tilted_iff hwZ (fun a => S a * D a)).1 (hmult hS hD₁ hD₂)
  have hSP := (integrable_tilted_iff hwZ (fun a => S a * ψ a)).1 (hmult hS hψ.continuous hcψ)
  have hdiff (a : TorusField L) : HasLineDerivAt ℝ S (U a) a (Pi.single 0 1) := by
    have hd := (torusSpinSum_hasDerivAt m g hg t (WithLp.toLp 2 a)
      (spinSum_integrable m g hg)).2
    change HasDerivAt (fun r : ℝ => S (a + r • Pi.single 0 1)) (U a) 0
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    have hcast : WithLp.toLp 2 (a + r • Pi.single 0 1) =
        (WithLp.toLp 2 a : TorusE L) + r • torusOriginDir := by
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, torusOriginDir, PiLp.single_apply]
      rw [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    simp only [S, torusSpinMean, hcast]
  have ibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := S) (f' := U) (g := ψw) (g' := partialAt ψw 0)
    (v := Pi.single 0 1)
    (hUD.congr (ae_of_all _ fun a => by
      change w a * (U a * ψ a) = U a * (w a * ψ a)
      ring))
    (hSD.congr (ae_of_all _ fun a => by
      change w a * (S a * D a) = S a * partialAt ψw 0 a
      rw [he₂]; ring))
    (hSP.congr (ae_of_all _ fun a => by
      change w a * (S a * ψ a) = S a * (w a * ψ a)
      ring))
    (fun a _ => hdiff a)
    (fun a _ => ((hψw.differentiable (by simp) a).hasFDerivAt.hasLineDerivAt (Pi.single 0 1)))
  change (∫ a, S a * partialAt ψw 0 a) = -∫ a, U a * ψw a at ibp
  simp_rw [he₂] at ibp
  change (∫ a, S a * D a ∂volume.tilted (fun a => -H a)) =
    -(∫ a, U a * ψ a ∂volume.tilted (fun a => -H a))
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul, ← mul_neg]
  congr 1
  simpa only [w, ψw, mul_left_comm] using ibp

private theorem weakGrad_weighted_pair (m g : ℝ)
    {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hZ : IsWeakGrad (torusGibbs L m g) Z G)
    {ψ : TorusField L → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    let H := gibbsEnergy L m g
    let D (a : TorusField L) := partialAt ψ 0 a - sitePartial 0 H a * ψ a
    (∫ a, Z a * (D a : ℂ) ∂torusGibbs L m g) =
      -(∫ a, G a 0 * (ψ a : ℂ) ∂torusGibbs L m g) := by
  let H := gibbsEnergy L m g
  let w (a : TorusField L) := Real.exp (-H a)
  let ψw (a : TorusField L) := w a * ψ a
  let D (a : TorusField L) := partialAt ψ 0 a - sitePartial 0 H a * ψ a
  have hw : ContDiff ℝ ∞ w := (S12Exist.smoothEnergy (L := L) m g).neg.exp
  have he (a : TorusField L) : partialAt ψw 0 a = w a * D a := by
    have hH := S12Exist.smoothEnergy (L := L) m g
    have hd := ((hH.differentiable (by simp) a).hasFDerivAt.neg).exp.mul
      (hψ.differentiable (by simp) a).hasFDerivAt
    change fderiv ℝ ψw a (Pi.single 0 1) = _
    rw [show fderiv ℝ ψw a = _ from hd.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, D, w, H, partialAt, sitePartial,
      Pi.neg_apply]
    ring
  have h := (hZ.2.2 ψw (hw.mul hψ) hcψ.mul_left 0).2.2
  simp_rw [he, Complex.ofReal_mul] at h
  change (∫ a, Z a * (D a : ℂ) ∂volume.tilted (fun a => -H a)) =
    -(∫ a, G a 0 * (ψ a : ℂ) ∂volume.tilted (fun a => -H a))
  rw [integral_tilted, integral_tilted]
  simp only [div_eq_inv_mul, mul_smul]
  rw [integral_smul, integral_smul, ← smul_neg]
  congr 1
  simpa only [w, ψw, Complex.ofReal_mul, Complex.real_smul, mul_left_comm] using h

/-- Identify the origin component of the weak gradient of the screened
response with the screened conditional walk mass. -/
public theorem response_origin_gradient_laplace
    (hwalk : WalkBounds.Stmt) (hkernel : KernelTorus.Stmt)
    (hstation : TorusLangevinStationaryReversible.Stmt) (hOne : OneFormIdentity.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {R A : ℝ} (hR : 0 < R) {Z G}
    (hZ : IsResponse (torusGibbs L m g) (wave 0) (waveCoeff 0) R A Z G) :
    ∀ᵐ a ∂torusGibbs L m g,
      ((∫ t in Ioi (0 : ℝ), Real.exp (-((R ^ 2)⁻¹) * t) *
        torusWalkAverage m g hg.le t.toNNReal (WithLp.toLp 2 a) : ℝ) : ℂ) =
        (L : ℂ) ^ 2 * (G a 0 / (A : ℂ)) := by
  let μ := torusGibbs L m g
  let μE := HelfferSjostrand.gibbs (torusPot L m g)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let s := (R ^ 2)⁻¹
  let C := (L : ℂ) ^ 2 / (A : ℂ)
  let F (t : ℝ) (a : TorusField L) :=
    Real.exp (-s * t) * torusWalkAverage m g hg.le t.toNNReal (WithLp.toLp 2 a)
  let U (a : TorusField L) : ℂ := ((∫ t, F t a ∂ν : ℝ) : ℂ)
  let V (a : TorusField L) : ℂ := C * G a 0
  let : IsProbabilityMeasure μ := (Bridge.torus_density m g hg).isProbabilityMeasure
  let : IsProbabilityMeasure μE := isProbabilityMeasure_tilted (integrable_exp_neg_torusPot m g hg)
  have hequiv : MeasurePreserving (WithLp.toLp 2 : TorusField L → TorusE L) μ μE :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, (gibbs_torusPot m g).symm⟩
  have hF : Integrable (Function.uncurry F) (ν.prod μ) := by
    have hi := torusWalkAverage_screen_integrable_prod hwalk hkernel hstation hg hsol
      (s := s) (by dsimp only [s]; positivity)
    exact ((MeasurePreserving.id ν).prod hequiv).integrable_comp_of_integrable hi
  have hU : Integrable U μ := Complex.ofRealCLM.integrable_comp hF.integral_prod_right
  have hV : Integrable V μ := ((hZ.2.1.2.1 0).integrable (by norm_num)).const_mul _
  have hev : U =ᵐ[μ] V := by
    apply ae_eq_of_integral_contDiff_smul_eq hU.locallyIntegrable hV.locallyIntegrable
    intro ψ hψ hcψ
    let D (a : TorusField L) := partialAt ψ 0 a - sitePartial 0 (gibbsEnergy L m g) a * ψ a
    have hD₁ : Continuous D := (OneForm.smoothPartial hψ 0).continuous.sub
      ((OneForm.smoothPartial (S12Exist.smoothEnergy m g) 0).continuous.mul hψ.continuous)
    have hD₂ : HasCompactSupport D := (OneForm.compactPartial hcψ 0).sub hcψ.mul_left
    have hDL : MemLp D 2 μ := hD₁.memLp_of_hasCompactSupport hD₂
    have h := response_spinMean_laplace_pair hstation hOne hg hsol hR hZ hD₁ hDL
    have hZpair : torusTimePair φ P Z D 0 = ∫ a, Z a * (D a : ℂ) ∂μ :=
      hsol.initial_law.integral_comp (hZ.2.1.1.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp hD₁).aestronglyMeasurable)
    have hscalar : ((∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (∫ a, torusSpinMean m g hg.le t.toNNReal (WithLp.toLp 2 a) * D a ∂μ) : ℝ) : ℂ) =
          C * (∫ a, Z a * (D a : ℂ) ∂μ) := by
      have ht (t : ℝ) :
          (∫ a, D (WithLp.ofLp a) * torusSpinMean m g hg.le t.toNNReal a ∂μE) =
            ∫ a, torusSpinMean m g hg.le t.toNNReal (WithLp.toLp 2 a) * D a ∂μ := by
        have hme : AEStronglyMeasurable (fun a : TorusE L =>
          D (WithLp.ofLp a) * torusSpinMean m g hg.le t.toNNReal a) μE :=
          ((hD₁.comp (PiLp.continuous_ofLp 2 _)).measurable.fun_mul
            ((spinSum (L := L)).continuous.measurable.comp
              (continuous_torusPath m g hg.le t.toNNReal).measurable).stronglyMeasurable.integral_prod_right'.measurable)
          |>.aestronglyMeasurable
        have hmap : (∫ a, D (WithLp.ofLp a) * torusSpinMean m g hg.le t.toNNReal a ∂μE) =
            ∫ a, D a * torusSpinMean m g hg.le t.toNNReal (WithLp.toLp 2 a) ∂μ := by
          rw [← hequiv.map_eq] at hme ⊢
          exact integral_map hequiv.aemeasurable hme
        exact hmap.trans (integral_congr_ae (ae_of_all _ fun a => mul_comm _ _))
      dsimp only at h
      rw [hZpair] at h
      simp_rw [show HelfferSjostrand.gibbs (torusPot L m g) = μE from rfl, ht] at h
      refine h.trans ?_
      dsimp only [C]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hneg : (∫ a, Z a * (D a : ℂ) ∂μ) = -(∫ a, G a 0 * (ψ a : ℂ) ∂μ) :=
      weakGrad_weighted_pair m g hZ.2.1 hψ hcψ
    have hb : ∃ K : ℝ, ∀ a, ‖ψ a‖ ≤ K := hcψ.exists_bound_of_continuous hψ.continuous
    obtain ⟨K, hK⟩ := hb
    have hFψ : Integrable (Function.uncurry fun t a => ψ a * F t a) (ν.prod μ) :=
      hF.bdd_mul (hψ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun p => hK p.2)
    have hswap : (∫ a, ψ a * (∫ t, F t a ∂ν) ∂μ) =
        ∫ t, ∫ a, ψ a * F t a ∂μ ∂ν := by
      simp_rw [← integral_const_mul]
      exact integral_integral_swap hFψ.swap
    have hpair (t : ℝ) :
        (∫ a, ψ a * F t a ∂μ) = - (Real.exp (-s * t) *
          ∫ a, torusSpinMean m g hg.le t.toNNReal (WithLp.toLp 2 a) * D a ∂μ) := by
      have hh := torusSpinMean_weak_initial_derivative hwalk m g hg t.toNNReal ψ hψ hcψ
      change (∫ a, torusSpinMean m g hg.le t.toNNReal (WithLp.toLp 2 a) * D a ∂μ) = _ at hh
      rw [hh, mul_neg, neg_neg, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun a => by dsimp only [F]; ring)
    simp_rw [Complex.real_smul, U, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, hswap]
    simp_rw [hpair, integral_neg, Complex.ofReal_neg]
    rw [hscalar, hneg, mul_neg, neg_neg]
    simp only [V, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by ring)
  refine hev.mono fun a ha => ha.trans ?_
  dsimp only [V, C]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end Phi44.Proofs.LocalApprox
