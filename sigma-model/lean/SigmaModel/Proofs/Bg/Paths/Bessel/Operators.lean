module

public import SigmaModel.Proofs.Bg.Paths.Bessel.Synthesis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Periodization and localization in the Bessel norm

The maps implement the comparison between the periodic norm in L8245–L8249
and the planar norm in L522, used for the nested cutoffs in L8308–L8313.
-/

public section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace SigmaModel.Bg.Bessel

private noncomputable def symbol (s : ℝ) (x : Amb 2) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (s / 2)

private theorem symbol_temperate (s : ℝ) : (symbol s).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _

private noncomputable def weightTest (s : ℝ) :
    𝓢(Amb 2, ℂ) →L[ℝ] 𝓢(Amb 2, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (symbol s)).restrictScalars ℝ

private theorem weightTest_apply (s : ℝ) (g : 𝓢(Amb 2, ℂ)) (x : Amb 2) :
    weightTest s g x = symbol s x • g x :=
  SchwartzMap.smulLeftCLM_apply_apply (symbol_temperate s) g x

private theorem fourier_vectorMode (g : 𝓢(Amb 2, ℂ)) {n : ℕ} (v : Values n) :
    𝓕 (vectorMode g v) = vectorMode (𝓕 g) v := by
  ext1 x
  simp only [SchwartzMap.fourier_coe, vectorMode_apply]
  simp only [Real.fourier_eq]
  let M := ContinuousLinearMap.toSpanSingleton ℂ v
  change _ = M (∫ y, Real.fourierChar (-inner ℝ y x) • g y)
  rw [← M.integral_comp_comm ((Real.fourierIntegral_convergent_iff x).2 g.integrable)]
  congr 1
  funext y
  simp [M]

private noncomputable def freqToBessel (n : ℕ) (s : ℝ) :
    PlaneL2 n →L[ℂ] BesselPotentialSpace (Amb 2) (Values n) s 2 :=
  let e := BesselPotentialSpace.toLpₗᵢ (Amb 2) (Values n) s 2
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (Lp.fourierTransformₗᵢ (Amb 2) (Values n)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def besselToDistr (n : ℕ) (s : ℝ) :
    BesselPotentialSpace (Amb 2) (Values n) s 2 →L[ℂ] 𝓢'(Amb 2, Values n) :=
  let e := BesselPotentialSpace.toLpₗᵢ (Amb 2) (Values n) s 2
  TemperedDistribution.besselPotential (Amb 2) (Values n) (-s) ∘L
    Lp.toTemperedDistributionCLM (Values n) volume 2 ∘L
    e.toContinuousLinearEquiv.toContinuousLinearMap

private theorem besselToDistr_apply {n : ℕ} {s : ℝ}
    (u : BesselPotentialSpace (Amb 2) (Values n) s 2) :
    besselToDistr n s u = u.toDistr := by
  simp only [besselToDistr, ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_apply]
  exact BesselPotentialSpace.besselPotential_neg_toLp_eq (f := u)

private theorem freqToBessel_vectorMode {n : ℕ} (s : ℝ) (f : 𝓢(Amb 2, ℂ))
    (v : Values n) :
    (freqToBessel n s ((vectorMode (weightTest s (𝓕 f)) v).toLp 2)).toDistr =
      (vectorMode f v : 𝓢'(Amb 2, Values n)) := by
  apply (fourierCLE ℂ 𝓢'(Amb 2, Values n)).injective
  let F := (vectorMode (weightTest s (𝓕 f)) v).toLp 2
  simp only [fourierCLE_apply, freqToBessel, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_symm_apply]
  change 𝓕 (TemperedDistribution.besselPotential _ _ (-s)
    ((𝓕⁻ F : PlaneL2 n) : 𝓢'(Amb 2, Values n))) = _
  rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
    Lp.fourier_toTemperedDistribution_eq, fourier_fourierInv_eq,
    Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.fourier_toTemperedDistributionCLM_eq, fourier_vectorMode]
  have ht : (fun x : Amb 2 => (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (symbol_temperate (-s))
  ext1 g
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  congr 1
  funext x
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, vectorMode_apply, vectorMode_apply, weightTest_apply]
  have hs : symbol (-s) x * symbol s x = 1 := by
    rw [symbol, symbol, ← Real.rpow_add (by positivity), show -s / 2 + s / 2 = 0 by ring,
      Real.rpow_zero]
  have hsc : (symbol (-s) x : ℂ) * (symbol s x : ℂ) = 1 := by exact_mod_cast hs
  simp only [Complex.real_smul, smul_eq_mul, smul_smul]
  let y : ℂ := (𝓕 f : 𝓢(Amb 2, ℂ)) x
  change ((symbol (-s) x : ℂ) * g x * ((symbol s x : ℂ) * y)) • v = (g x * y) • v
  apply congrArg (fun c : ℂ => c • v)
  calc
    _ = ((symbol (-s) x : ℂ) * (symbol s x : ℂ)) * (g x * y) := by ring
    _ = _ := by rw [hsc, one_mul]

private theorem norm_forward_kernel (a : Amb 2) (L s : ℝ) (hL : 0 < L)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, ∀ k x,
      ‖(negativeWeight s k • weightTest s (𝓕 (cutoffSquareMode a L k χ hc))) x‖ ≤
        C * decay (x - frequency L k) := by
  obtain ⟨C, _, h⟩ := weighted_mode_decay a L s hL χ hc
  refine ⟨C, fun k x => ?_⟩
  rw [smul_apply, weightTest_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (negativeWeight_pos s k).le,
    Real.norm_of_nonneg (show 0 ≤ symbol s x by unfold symbol; positivity)]
  simpa [symbol, mul_left_comm, mul_assoc] using h k x

private theorem localize : BesselLocalize.Stmt := by
  intro n a L ε hL _ χ hc _
  let K (k : Mode) := negativeWeight (-ε) k •
    weightTest (-ε) (𝓕 (cutoffSquareMode a L k χ hc))
  obtain ⟨C, hC⟩ := norm_forward_kernel a L (-ε) hL χ hc
  obtain ⟨T, hT⟩ := synthesis (n := n) L hL K hC
  let U := freqToBessel n (-ε)
  refine ⟨U.comp T, fun z g => ?_⟩
  let eval := PointwiseConvergenceCLM.evalCLM (σ := RingHom.id ℂ) (F := Values n) g
  have h := (eval.comp ((besselToDistr n (-ε)).comp U)).hasSum (hT z)
  simp only [ContinuousLinearMap.comp_apply, besselToDistr_apply] at h
  refine h.congr_fun fun k => ?_
  symm
  change (U ((vectorMode (K k) (z k)).toLp 2)).toDistr g = _
  have hw : negativeWeight (-ε) k = (negativeWeight ε k)⁻¹ := by
    rw [negativeWeight, negativeWeight, ← Real.rpow_neg (by rw [← norm_modeVector_sq]; positivity)]
    congr 1
    ring
  have hvector : vectorMode (K k) (z k) =
      vectorMode (weightTest (-ε) (𝓕 (cutoffSquareMode a L k χ hc)))
        ((negativeWeight ε k)⁻¹ • z k) := by
    ext1 x
    simp only [K, hw, smul_apply, vectorMode_apply, smul_assoc]
    exact smul_comm ((negativeWeight ε k)⁻¹ : ℝ) _ _
  rw [hvector, freqToBessel_vectorMode, SchwartzMap.coe_apply]
  simp only [vectorMode_apply, cutoffMode_apply, smul_smul]
  rw [← integral_smul_const]
  congr 1
  funext x
  rw [mul_comm (g x) (χ x * squareMode a L k x)]

private noncomputable def periodTest (a : Amb 2) (L s : ℝ) (χ : 𝓢(Amb 2, ℂ))
    (hc : HasCompactSupport χ) (k : Mode) : 𝓢(Amb 2, ℂ) :=
  negativeWeight s k • weightTest s (𝓕⁻ (cutoffSquareMode a L (-k) χ hc))

private noncomputable def conjTest (g : 𝓢(Amb 2, ℂ)) : 𝓢(Amb 2, ℂ) :=
  g.postcompCLM (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap

@[simp] private theorem conjTest_apply (g : 𝓢(Amb 2, ℂ)) (x : Amb 2) :
    conjTest g x = conj (g x) := by
  rw [conjTest, SchwartzMap.postcompCLM_apply]
  rfl

private theorem norm_period_kernel (a : Amb 2) (L s : ℝ) (hL : 0 < L)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, ∀ k x, ‖conjTest (periodTest a L s χ hc k) x‖ ≤
      C * decay (x - frequency L k) := by
  obtain ⟨C, hC⟩ := norm_forward_kernel a L s hL χ hc
  refine ⟨C, fun k x => ?_⟩
  have hw : negativeWeight s (-k) = negativeWeight s k := by
    simp [negativeWeight, modeSq]
  have h := hC (-k) (-x)
  rw [frequency_neg, show -x - -frequency L k = -(x - frequency L k) by abel, decay_neg] at h
  simp only [norm_neg, hw, smul_apply, weightTest_apply, symbol] at h
  simpa only [conjTest_apply, Complex.norm_conj, periodTest, smul_apply,
    weightTest_apply, symbol, SchwartzMap.fourierInv_apply_eq,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.coe_neg, norm_neg]
    using h

private theorem synthesis_adjoint_eval {n : ℕ} (K : Mode → 𝓢(Amb 2, ℂ))
    (T : FourierSpace n →L[ℂ] PlaneL2 n)
    (hT : ∀ z, HasSum (fun k => (vectorMode (conjTest (K k)) (z k)).toLp 2) (T z))
    (f : PlaneL2 n) (k : Mode) :
    T.adjoint f k = (f : 𝓢'(Amb 2, Values n)) (K k) := by
  classical
  apply ext_inner_left ℂ
  intro v
  have he := lp.inner_single_left (𝕜 := ℂ) k v (T.adjoint f)
  rw [← he, T.adjoint_inner_right,
    synthesis_single _ T hT, L2.inner_def, Lp.toTemperedDistribution_apply]
  have hi : Integrable (fun x => K k x • f x) := by
    have hm : MemLp (fun x => K k x • f x) 1 volume :=
      ((K k).memLp 2 volume).smul (Lp.memLp f)
    exact memLp_one_iff_integrable.mp hm
  change _ = (innerSL ℂ v) (∫ x, K k x • f x)
  rw [← (innerSL ℂ v).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [(vectorMode (conjTest (K k)) v).coeFn_toLp 2] with x hx
  rw [hx, vectorMode_apply, conjTest_apply, inner_smul_left, innerSL_apply_apply, inner_smul_right]
  simp

private theorem periodize : BesselPeriodize.Stmt := by
  intro n a L ε hL _ χ hc _
  let K := periodTest a L ε χ hc
  obtain ⟨C, hC⟩ := norm_period_kernel a L ε hL χ hc
  obtain ⟨T, hT⟩ := synthesis (n := n) L hL (fun k => conjTest (K k)) hC
  let F : PlaneL2 n →L[ℂ] PlaneL2 n :=
    (Lp.fourierTransformₗᵢ (Amb 2) (Values n)).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (BesselPotentialSpace.toLpₗᵢ (Amb 2) (Values n) (-ε) 2).toContinuousLinearEquiv
    |>.toContinuousLinearMap
  refine ⟨((L ^ 2)⁻¹ : ℝ) • (T.adjoint.comp (F.comp B)), fun u k => ?_⟩
  simp only [smul_apply, ContinuousLinearMap.comp_apply, lp.coeFn_smul,
    Pi.smul_apply, B, F, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]
  change ((L ^ 2)⁻¹ : ℝ) • T.adjoint (𝓕 u.toLp) k = _
  rw [synthesis_adjoint_eval K T hT, ← Lp.fourier_toTemperedDistribution_eq]
  rw [← smul_smul]
  congr 1
  let U : 𝓢(Amb 2, ℂ) →L[ℂ] Values n := 𝓕 (u.toLp : 𝓢'(Amb 2, Values n))
  change U (negativeWeight ε k • _) = _
  rw [U.map_smul_of_tower]
  congr 1
  change 𝓕 (u.toLp : 𝓢'(Amb 2, Values n)) _ = _
  rw [← BesselPotentialSpace.besselPotential_neg_toLp_eq (f := u)]
  rw [TemperedDistribution.besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    TemperedDistribution.fourier_apply]
  congr 1
  rw [neg_neg]
  apply congrArg (fun f : 𝓢(Amb 2, ℂ) => (𝓕 f : 𝓢(Amb 2, ℂ)))
  exact (SchwartzMap.smulLeftCLM_ofReal ℂ (symbol_temperate ε)
    (𝓕⁻ (cutoffSquareMode a L (-k) χ hc) : 𝓢(Amb 2, ℂ))).symm

end SigmaModel.Bg.Bessel

namespace SigmaModel.Bg

theorem BesselPeriodize.proof : BesselPeriodize.Stmt := Bessel.periodize

theorem BesselLocalize.proof : BesselLocalize.Stmt := Bessel.localize

end SigmaModel.Bg
