module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.KTorus.WeakEvolution
import Phi44.Proofs.S1314.KTorus.FlowIntegration
import Phi44.Proofs.S1314.KTorus.GibbsStein
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S1314.TorusRev.DriverPath
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Exist.IntegrationByParts
import Phi44.Proofs.S12.Testing.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Identification of the screened response with the time-Laplace transform,
using the scalar weak generator and Gibbs integration by parts. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

private theorem integral_of_screened_evolution
    {Y J : ℝ → ℂ} {s A M N : ℝ} (hs : 0 < s) (hA : 0 < A)
    (hY : ContinuousOn Y (Ici 0)) (hJ : ContinuousOn J (Ici 0))
    (hYb : ∀ t ≥ 0, ‖Y t‖ ≤ M) (hJb : ∀ t ≥ 0, ‖J t‖ ≤ N)
    (he : ∀ t ≥ 0, Y t - Y 0 = ∫ r in 0..t, (s : ℂ) * Y r - (A : ℂ) * J r) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) : ℂ) * J t) = Y 0 / (A : ℂ) := by
  let E (t : ℝ) : ℂ := Real.exp (-s * t)
  let F (t : ℝ) := E t * Y t
  let D (t : ℝ) := (s : ℂ) * Y t - (A : ℂ) * J t
  let D' (t : ℝ) := D (max 0 t)
  have hc : ContinuousOn D (Ici 0) := (continuousOn_const.mul hY).sub (continuousOn_const.mul hJ)
  have hc' : Continuous D' :=
    hc.comp_continuous (show Continuous (fun t : ℝ => max 0 t) from continuous_const.max continuous_id)
      (fun _ => le_max_left _ _)
  have hprim (t : ℝ) (ht : 0 ≤ t) : Y t = Y 0 + ∫ r in 0..t, D' r := by
    have hh := he t ht
    rw [sub_eq_iff_eq_add'] at hh
    refine hh.trans (congrArg (Y 0 + ·) ?_)
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    exact (congrArg D (max_eq_right hr.1)).symm
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt Y (D t) t := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hc'.intervalIntegrable 0 t)
      hc'.aestronglyMeasurable.stronglyMeasurableAtFilter hc'.continuousAt).const_add (Y 0)
    have hEq : D' t = D t := congrArg D (max_eq_right ht.le)
    rw [hEq] at h
    exact h.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht) fun r hr => hprim r hr.le)
  have hE (t : ℝ) : HasDerivAt E (-(s : ℂ) * E t) t := by
    have h := Real.hasDerivAt_exp (-s * t) |>.comp t ((hasDerivAt_id t).const_mul (-s))
    have hh := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt E ((Real.exp (-s * t) * (-s * 1) : ℝ) : ℂ) t at hh
    simpa only [E, mul_one, Complex.ofReal_mul, Complex.ofReal_neg, mul_comm] using hh
  have hdF (t : ℝ) (ht : 0 < t) : HasDerivAt F (-(A : ℂ) * (E t * J t)) t := by
    have h := (hE t).mul (hd t ht)
    convert h using 1
    dsimp only [D]
    ring
  have hEc : Continuous E := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hF (t : ℝ) (ht : 0 ≤ t) :
      (-(A : ℂ)) * (∫ r in 0..t, E r * J r) = F t - Y 0 := by
    have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := (uIcc_of_le ht).symm ▸ Icc_subset_Ici_self
    have hInt : IntervalIntegrable (fun r => -(A : ℂ) * (E r * J r)) volume 0 t :=
      ((continuousOn_const.mul (hEc.continuousOn.mul hJ)).mono hsub).intervalIntegrable
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hEc.continuousOn.mul hY).mono Icc_subset_Ici_self) (fun r hr => hdF r hr.1) hInt
    rw [intervalIntegral.integral_const_mul] at h
    simpa only [F, E, Pi.mul_apply, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] using h
  have hInt : IntegrableOn (fun r => E r * J r) (Ioi 0) := by
    have hb := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul N
    refine hb.mono' ((hEc.continuousOn.mul (hJ.mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, show ‖E t‖ = Real.exp (-s * t) from
      (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.exp_pos _).le), mul_comm N]
    exact mul_le_mul_of_nonneg_left (hJb t ht.le) (Real.exp_pos _).le
  have hL := (intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id).const_mul (-(A : ℂ))
  have hFt : Tendsto F atTop (𝓝 0) := by
    have htE : Tendsto (fun t : ℝ => Real.exp (-s * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hs))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hb := htE.mul_const M
    rw [zero_mul] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change ‖E t * Y t‖ ≤ _
    rw [norm_mul, show ‖E t‖ = Real.exp (-s * t) from
      (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (hYb t ht) (Real.exp_pos _).le
  have hLim := tendsto_nhds_unique hL
    ((hFt.sub_const (Y 0)).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hF t ht).symm))
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  apply (eq_div_iff hAc).2
  rw [zero_sub, neg_mul, neg_inj] at hLim
  simpa only [E, mul_comm] using hLim

private theorem response_weakGenerator (m g : ℝ) (hg : 0 < g) {R A : ℝ}
    (j : TorusSite L) {Z G} (hZ : IsResponse (torusGibbs L m g) (wave j) (waveCoeff j) R A Z G) :
    IsWeakGenerator (torusGibbs L m g) Z G
      (fun z => (((R ^ 2)⁻¹ : ℝ) : ℂ) * Z z - (A : ℂ) * wave j z) := by
  let μ := torusGibbs L m g
  let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
  let b : TorusField L → ℂ := s • Z - (A : ℂ) • wave j
  have hb (z : TorusField L) : b z = s * Z z - (A : ℂ) * wave j z := by
    simp only [b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change IsWeakGenerator μ Z G (fun z => s * Z z - (A : ℂ) * wave j z)
  rw [← funext hb]
  have hX : MemLp (wave j) 2 μ := Bridge.wave_memLp m g hg j
  have hZL : MemLp Z 2 μ := hZ.2.1.1
  have hBL : MemLp b 2 μ := (hZL.const_smul s).sub (hX.const_smul (A : ℂ))
  refine ⟨hZ.2.1, hBL, fun f F hf => ?_⟩
  have hh := hZ.2.2.2 f F hf
  change _ = -(l2Inner μ f (s • Z - (A : ℂ) • wave j))
  rw [S12Testing.scalar_sub hf.1 (hZL.const_smul s) (hX.const_smul (A : ℂ)),
    S12Testing.scalar_scale f Z s, S12Testing.scalar_scale f (wave j) (A : ℂ)]
  change l2InnerField μ F G + s * l2Inner μ f Z = _ at hh
  rw [neg_sub]
  exact eq_sub_of_add_eq hh

private theorem response_score_memLp (hOne : OneFormIdentity.Stmt) (m g : ℝ) (hg : 0 < g)
    {Z : TorusField L → ℂ} {G} (hZ : IsWeakGrad (torusGibbs L m g) Z G) :
    ∀ i, MemLp (fun z => sitePartial i (gibbsEnergy L m g) z • Z z) 2 (torusGibbs L m g) := by
  have h := (hOne L m g hg Finset.univ (fun z _ => Z z) (fun z _ i => G z i)
    (by simp) (fun _ => hZ)).1
  simpa only [Complex.real_smul] using h

/-- The time-Laplace symbol equals the real response normalization at every positive radius. -/
theorem torusDynSymbol_eq_response
    (hstation : TorusLangevinStationaryReversible.Stmt) (hOne : OneFormIdentity.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {R A : ℝ} (hR : 0 < R) (j : TorusSite L) {Z G}
    (hZ : IsResponse (torusGibbs L m g) (wave j) (waveCoeff j) R A Z G) :
    torusDynSymbol φ P R j = (A : ℂ) := by
  let μ := torusGibbs L m g
  let f (z : TorusField L) := sitePartial 0 (gibbsEnergy L m g) z
  let s : ℝ := (R ^ 2)⁻¹
  let X := wave j
  let b (z : TorusField L) := (s : ℂ) * Z z - (A : ℂ) * X z
  let Y := torusTimePair φ P Z f
  let J := torusTimePair φ P X f
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hR)
  have hd := Bridge.torus_density (L := L) m g hg
  have hf : Continuous f := by
    change Continuous (sitePartial 0 (gibbsEnergy L m g))
    rw [funext (sitePartial_gibbsEnergy_eq_neg_drift m g 0)]
    exact ((continuous_apply _).comp (TorusRev.continuous_torusLangevinDrift m g)).neg
  have hf₂ : MemLp f 2 μ := S12Exist.score_memLp m g hg hd _
  have hx₂ : MemLp X 2 μ := Bridge.wave_memLp m g hg j
  have hLaw := (hstation L m g hg Ω P ξ φ hsol).1
  have hY := torusTimePair_continuous hLaw hsol.continuous hZ.2.1.1 hf hf₂
  have hJ := torusTimePair_continuous hLaw hsol.continuous hx₂ hf hf₂
  have hb (t : ℝ) (ht : 0 ≤ t) :
      torusTimePair φ P b f t = (s : ℂ) * Y t - (A : ℂ) * J t := by
    have hi (u : TorusField L → ℂ) (hu : MemLp u 2 μ) (c : ℂ) :
        Integrable (fun w => c * (u (φ 0 w) * (f (φ t w) : ℂ))) P := by
      exact ((((hLaw 0 le_rfl).memLp_comp hu).integrable_mul
        (Complex.ofRealCLM.comp_memLp' ((hLaw t ht).memLp_comp hf₂))).congr
          (ae_of_all _ fun _ => Pi.mul_apply ..)).const_mul c
    have hEq (w : Ω) : b (φ 0 w) * (f (φ t w) : ℂ) =
        (s : ℂ) * (Z (φ 0 w) * (f (φ t w) : ℂ)) -
          (A : ℂ) * (X (φ 0 w) * (f (φ t w) : ℂ)) := by
      dsimp only [b]
      ring
    simp only [torusTimePair, hEq, Y, J]
    rw [integral_sub (hi Z hZ.2.1.1 _) (hi X hx₂ _), integral_const_mul, integral_const_mul]
  have he (t : ℝ) (ht : 0 ≤ t) : Y t - Y 0 =
      ∫ r in 0..t, (s : ℂ) * Y r - (A : ℂ) * J r := by
    have hh := torusTimePair_weak_evolution hg hsol hstation (response_weakGenerator m g hg j hZ)
      (response_score_memLp hOne m g hg hZ.2.1) hf hf₂ t.toNNReal
    rw [Real.coe_toNNReal _ ht] at hh
    change Y t - Y 0 = ∫ r in 0..t, torusTimePair φ P b f r at hh
    refine hh.trans (intervalIntegral.integral_congr ?_)
    intro r hr
    rw [uIcc_of_le ht] at hr
    exact hb r hr.1
  have hLap := integral_of_screened_evolution hs hZ.1 hY hJ
    (fun t ht => torusTimePair_norm_le hLaw hZ.2.1.1 hf₂ ht)
    (fun t ht => torusTimePair_norm_le hLaw hx₂ hf₂ ht) he
  have h0 : Y 0 = waveCoeff j 0 := by
    have hh : meanField μ G 0 =
        l2Inner μ (fun z => (f z : ℂ)) Z :=
      S12Exist.meanGradient_eq_score (S12Exist.smoothEnergy m g) hd hZ.2.1 0 hf₂
    have hi : AEStronglyMeasurable (fun z => Z z * (f z : ℂ)) μ :=
      hZ.2.1.1.aestronglyMeasurable.mul (Complex.ofRealCLM.comp_memLp' hf₂).aestronglyMeasurable
    unfold Y torusTimePair
    rw [← hZ.2.2.1, hh]
    refine (hsol.initial_law.integral_comp hi).trans ?_
    unfold l2Inner
    simp only [Complex.conj_ofReal, mul_comm, μ]
  change (∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) : ℂ) * J t) = Y 0 / (A : ℂ) at hLap
  rw [h0] at hLap
  have hLink (t : ℝ) (ht : 0 ≤ t) :
      J t = ∑ x, waveCoeff j x * (torusDynKernel φ P t x : ℂ) := by
    have hpair (x : TorusSite L) :
        (∫ w, φ 0 w x * f (φ t w) ∂P) = torusDynKernel φ P t x := by
      have hk := torusDynKernel_eq_integral_flowSpin_partial hstation hg hsol t.toNNReal x
      rw [integral_flowSpin_partial_eq_score hstation hg hsol] at hk
      rw [Real.coe_toNNReal _ ht] at hk
      have h := torus_pairing_reverse hstation hg hsol ht f (fun z => z x) hf.measurable
        (measurable_pi_apply x)
      have hinit (z : TorusField L) : f z = -torusLangevinDrift L m g z 0 :=
        sitePartial_gibbsEnergy_eq_neg_drift m g 0 z
      simp only [← hinit] at hk
      calc
        _ = ∫ w, f (φ t w) * φ 0 w x ∂P :=
          integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
        _ = _ := h.trans hk.symm
    have hi (x : TorusSite L) : Integrable (fun w => waveCoeff j x *
        ((φ 0 w x * f (φ t w) : ℝ) : ℂ)) P := by
      have hspin : MemLp (fun z : TorusField L => z x) 2 μ := by
        simpa only [pow_one] using S12Exist.torusPower_memLp m g hg hd x 1
      have hh := ((hLaw 0 le_rfl).memLp_comp hspin).integrable_mul ((hLaw t ht).memLp_comp hf₂)
      exact (Complex.ofRealCLM.integrable_comp (hh.congr (ae_of_all _ fun _ => Pi.mul_apply ..))).const_mul _
    unfold J torusTimePair X wave
    simp only [Finset.sum_mul, mul_assoc, ← Complex.ofReal_mul, integral_finsetSum _ (fun x _ => hi x),
      integral_const_mul, integral_complex_ofReal, hpair]
  let c : ℂ := ((L : ℂ) ^ 2)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast NeZero.ne L))
  have hc' : conj c = c := by simp only [c, map_inv₀, map_pow, Complex.conj_natCast]
  have hInv : (∫ r in Ioi (0 : ℝ), conj ((Real.exp (-s * r) : ℂ) * J r) ∂volume) =
      c * torusDynSymbolInv φ P R j := by
    unfold torusDynSymbolInv
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change conj ((Real.exp (-s * r) : ℂ) * J r) = c * torusLaplaceIntegrand φ P R j r
    rw [hLink r hr.le, map_mul, map_sum, Complex.conj_ofReal, torusLaplaceIntegrand]
    have hExp : -s * r = -r / R ^ 2 := by dsimp [s]; ring
    have hsum : (∑ x : TorusSite L, conj (waveCoeff j x * (torusDynKernel φ P r x : ℂ))) =
        c * ∑ x : TorusSite L, Complex.exp (-(Complex.I * (wavePhase j x : ℂ))) *
          (torusDynKernel φ P r x : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change conj ((c * Complex.exp (wavePhase j x * Complex.I)) *
        (torusDynKernel φ P r x : ℂ)) = _
      rw [map_mul, map_mul, hc', Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [show (wavePhase j x : ℂ) * -Complex.I = -(Complex.I * (wavePhase j x : ℂ)) by ring]
      ring
    rw [hExp, hsum]
    ring
  rw [integral_conj, hLap, map_div₀, Complex.conj_ofReal] at hInv
  have hWave : waveCoeff j 0 = c := by simp [waveCoeff, wavePhase, c]
  rw [hWave, hc', div_eq_mul_inv] at hInv
  have hv := mul_left_cancel₀ hc hInv
  rw [torusDynSymbol, ← hv, inv_inv]

end Phi44.Proofs.KTorus
