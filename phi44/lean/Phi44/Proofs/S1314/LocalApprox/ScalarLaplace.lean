module

public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S12.Integration
public import Phi44.Proofs.S1314.KTorus.CompactEvolution
import Phi44.Proofs.S1314.KTorus.WeakEvolution
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Testing.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Scalar Laplace representation against an arbitrary continuous square-integrable
test. This extends the score pairing in `KTorus.Screening` to the tests needed
for the weak derivative in Theorem D, Step 3 (paper lines 4979–4981).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Phi44.Proofs.LocalApprox

open KTorus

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

/-- The screened scalar response is the Laplace transform of the transition
mean, tested against an arbitrary continuous square-integrable function. -/
public theorem response_laplace_pair
    (hstation : TorusLangevinStationaryReversible.Stmt) (hOne : OneFormIdentity.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {R A : ℝ} (hR : 0 < R) (j : TorusSite L) {Z G}
    (hZ : IsResponse (torusGibbs L m g) (wave j) (waveCoeff j) R A Z G)
    {f : TorusField L → ℝ} (hf : Continuous f) (hf₂ : MemLp f 2 (torusGibbs L m g)) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-((R ^ 2)⁻¹) * t) : ℂ) * torusTimePair φ P (wave j) f t) =
      torusTimePair φ P Z f 0 / (A : ℂ) := by
  let μ := torusGibbs L m g
  let s : ℝ := (R ^ 2)⁻¹
  let X := wave j
  let b (z : TorusField L) := (s : ℂ) * Z z - (A : ℂ) * X z
  let Y := torusTimePair φ P Z f
  let J := torusTimePair φ P X f
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hR)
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
  exact hLap

end Phi44.Proofs.LocalApprox
