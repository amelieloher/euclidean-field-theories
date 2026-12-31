module

public import Phi44.Proofs.S12.Bochner.CompactGraph
import Phi44.Proofs.S12.OneForm.Assembly
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The smooth scalar Bochner identity and the bounded curvature form on L². -/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

@[expose] noncomputable def secondPartial (H : (X → ℝ) → ℝ) (i j : X) (z : X → ℝ) :=
  sitePartial j (sitePartial i H) z

private theorem secondPartial_continuous {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (i j : X) :
    Continuous (secondPartial H i j) :=
  (smoothPartial (smoothPartial hH i) j).continuous

@[expose] noncomputable def scalarHess (a : (X → ℝ) → ℂ) (z : X → ℝ) (i j : X) :=
  partialAt (partialAt a i) j z

theorem scalarHess_memLp {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (i j : X) :
    MemLp (fun z => scalarHess a z i j) 2 μ :=
  (smoothPartial (smoothPartial ha i) j).continuous.memLp_of_hasCompactSupport
    (compactPartial (compactPartial hc i) j)

private theorem scalarHess_symm {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (i j : X) (z : X → ℝ) :
    scalarHess a z i j = scalarHess a z j i := by
  have hd := (ha.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change fderiv ℝ (fun y => fderiv ℝ a y (Pi.single i 1)) z (Pi.single j 1) =
    fderiv ℝ (fun y => fderiv ℝ a y (Pi.single j 1)) z (Pi.single i 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using ha.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)

omit [Fintype X] [DecidableEq X] in
theorem normSq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [Fintype X] [DecidableEq X] in
private theorem boundedMultiplier_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) {p : α → ℝ} {M : ℝ}
    (hp : AEStronglyMeasurable p μ) (hM : ∀ z, |p z| ≤ M) :
    MemLp (fun z => p z • f z) 2 μ := by
  refine hf.of_le_mul (c := M) (hp.smul hf.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)

omit [Fintype X] [DecidableEq X] in
private noncomputable def multiplyLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} {M : ℝ} (hp : AEStronglyMeasurable p μ) (hM : ∀ z, |p z| ≤ M)
    (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (boundedMultiplier_memLp (Lp.memLp f) hp hM).toLp (fun z => p z • f z)

omit [Fintype X] [DecidableEq X] in
private theorem coe_multiplyLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} {M : ℝ} (hp : AEStronglyMeasurable p μ) (hM : ∀ z, |p z| ≤ M)
    (f : Lp ℂ 2 μ) : multiplyLp hp hM f =ᵐ[μ] fun z => p z • f z :=
  (boundedMultiplier_memLp (Lp.memLp f) hp hM).coeFn_toLp

omit [Fintype X] [DecidableEq X] in
private theorem continuous_multiplyLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} {M : ℝ} (hp : AEStronglyMeasurable p μ) (hM : ∀ z, |p z| ≤ M) :
    Continuous (multiplyLp hp hM : Lp ℂ 2 μ → Lp ℂ 2 μ) := by
  have hL : LipschitzWith (Real.toNNReal M) (multiplyLp hp hM : Lp ℂ 2 μ → Lp ℂ 2 μ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (multiplyLp hp hM f) (multiplyLp hp hM g), Lp.coeFn_sub f g,
      coe_multiplyLp hp hM f, coe_multiplyLp hp hM g] with z h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, h3, h4, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left _ _)) (norm_nonneg _)
  exact hL.continuous

section Curvature

variable {H : (X → ℝ) → ℝ} {M : ℝ}

/-- The real quadratic form of the Hessian of the energy, acting on weighted L² classes. -/
noncomputable def curvature (hH : ContDiff ℝ ∞ H) (hP : ∀ i j z, |secondPartial H i j z| ≤ M)
    (v : X → Lp ℂ 2 (gibbsLaw H)) : ℝ :=
  (∑ i, ∑ j, ⟪v i, multiplyLp (secondPartial_continuous hH i j).aestronglyMeasurable (hP i j) (v j)⟫_ℂ).re

theorem curvature_continuous (hH : ContDiff ℝ ∞ H) (hP : ∀ i j z, |secondPartial H i j z| ≤ M) :
    Continuous (curvature hH hP) :=
  Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_apply i).inner
      ((continuous_multiplyLp _ _).comp (continuous_apply j)))

theorem curvature_zero (hH : ContDiff ℝ ∞ H) (hP : ∀ i j z, |secondPartial H i j z| ≤ M) :
    curvature hH hP 0 = 0 := by
  simp [curvature]

theorem curvature_integral (hH : ContDiff ℝ ∞ H) (hP : ∀ i j z, |secondPartial H i j z| ≤ M)
    {v : (X → ℝ) → X → ℂ} (hv : ∀ i, MemLp (fun z => v z i) 2 (gibbsLaw H)) :
    curvature hH hP (fun i => (hv i).toLp (fun z => v z i)) =
      ∫ z, (∑ i, ∑ j, conj (v z i) * (secondPartial H i j z : ℂ) * v z j).re ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let V := fun i => (hv i).toLp (fun z => v z i)
  let W := fun i j => multiplyLp (secondPartial_continuous hH i j).aestronglyMeasurable (hP i j) (V j)
  have he (i j : X) : (fun z => ⟪V i z, W i j z⟫_ℂ) =ᵐ[μ]
      fun z => conj (v z i) * (secondPartial H i j z : ℂ) * v z j := by
    filter_upwards [(hv i).coeFn_toLp, (hv j).coeFn_toLp,
      coe_multiplyLp (secondPartial_continuous hH i j).aestronglyMeasurable (hP i j) (V j)]
      with z h1 h2 h3
    rw [h3, show V i z = v z i from h1, show V j z = v z j from h2, RCLike.inner_apply',
      Complex.real_smul, mul_assoc]
  have hi (i j : X) : Integrable
      (fun z => conj (v z i) * (secondPartial H i j z : ℂ) * v z j) μ :=
    (L2.integrable_inner (𝕜 := ℂ) (V i) (W i j)).congr (he i j)
  have hp (i j : X) : ⟪V i, W i j⟫_ℂ =
      ∫ z, conj (v z i) * (secondPartial H i j z : ℂ) * v z j ∂μ :=
    (L2.inner_def _ _).trans (integral_congr_ae (he i j))
  change (∑ i, ∑ j, ⟪V i, W i j⟫_ℂ).re = _
  calc
    _ = (∫ z, ∑ i, ∑ j, conj (v z i) * (secondPartial H i j z : ℂ) * v z j ∂μ).re := by
      congr 1
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
      simp_rw [hp, integral_finsetSum _ (fun j _ => hi _ j)]
    _ = _ := (integral_re (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hi i j)).symm

end Curvature

theorem smooth_bochner {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {M : ℝ} (hP : ∀ i j z, |secondPartial H i j z| ≤ M)
    {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    letI : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
    ‖(smoothGraph hH hd a ha hc).2.2‖ ^ 2 =
      (∑ i, ∑ j, ‖(scalarHess_memLp ha hc i j (μ := gibbsLaw H)).toLp
        (fun z => scalarHess a z i j)‖ ^ 2) +
      curvature hH hP (smoothGraph hH hd a ha hc).2.1 := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let V := classicalGrad a
  let D := fun z i => adjoint H i (partialAt a i) z
  have hm (i : X) :
      MemLp (fun z => D z i) 2 μ :=
    (scalarHess_memLp ha hc i i).neg.add
      (by
        have h := ((smoothPartial hH i).continuous.smul
          (smoothPartial ha i).continuous).memLp_of_hasCompactSupport
            (μ := μ) (p := 2) (compactPartial hc i).smul_left
        exact h.ae_eq (ae_of_all _ fun z => Complex.real_smul.symm))
  have hi (i j : X) : Integrable (fun z => conj (V z i) * (secondPartial H i j z : ℂ) * V z j) μ := by
    have hv (i : X) : MemLp (fun z => V z i) 2 μ := (smoothWeakGrad ha hc).2.1 i
    have hb := boundedMultiplier_memLp (hv j)
      (secondPartial_continuous hH i j).aestronglyMeasurable (hP i j)
    simpa only [Complex.real_smul, mul_assoc] using integrableInner (hv i) hb
  have hp (i j : X) := adjointPair hH (smoothPartial ha i) (smoothPartial ha j)
    (compactPartial hc i) (compactPartial hc j) i j
  have he := assemble Finset.univ V D (scalarHess a) (fun z i j => secondPartial H i j z)
    (fun z i hi => (hi (Finset.mem_univ _)).elim) hm (scalarHess_memLp ha hc) hi hp
  have hs : (fun z => ∑ i, D z i) = -generator H a := by
    funext z
    change (∑ i, D z i) = -generator H a z
    simp only [D, generator, adjoint, drift, classicalGrad, Complex.real_smul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, neg_add, neg_neg, sub_eq_add_neg]
  have hsym (z : X → ℝ) (i j : X) : scalarHess a z i j - scalarHess a z j i = 0 :=
    sub_eq_zero.mpr (scalarHess_symm ha i j z)
  simp only [hsym, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, ENNReal.toReal_zero,
    Finset.sum_const_zero, mul_zero, add_zero] at he
  have he' (z : X → ℝ) : (∑ i, D z i) = -generator H a z := congrFun hs z
  simp only [he', enorm_neg] at he
  simp only [smoothGraph, graph]
  rw [curvature_integral hH hP ((smoothWeakGrad ha hc).2.1)]
  simp_rw [normSq_toLp, ← sqNormReal (scalarHess_memLp ha hc _ _),
    ← sqNormReal (generator_memLp hH ha hc)]
  exact he.symm

private theorem partial_sub {a b : (X → ℝ) → ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (i : X) (z : X → ℝ) :
    partialAt (a - b) i z = partialAt a i z - partialAt b i z := by
  simp only [partialAt, fderiv_sub (ha z) (hb z), sub_apply]

@[expose] noncomputable def hessianLp {H : (X → ℝ) → ℝ} (hd : HasGibbsDensity H)
    {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (i j : X) :
    Lp ℂ 2 (gibbsLaw H) :=
  letI : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  (scalarHess_memLp ha hc i j).toLp (fun z => scalarHess a z i j)

theorem hessianLp_sub {H : (X → ℝ) → ℝ} (hd : HasGibbsDensity H)
    {a b : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) (i j : X) :
    hessianLp hd (ha.sub hb) (hac.sub hbc) i j =
      hessianLp hd ha hac i j - hessianLp hd hb hbc i j := by
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  have he (i : X) : partialAt (a - b) i = partialAt a i - partialAt b i :=
    funext (partial_sub (ha.differentiable (by simp)) (hb.differentiable (by simp)) i)
  have he' (z : X → ℝ) : scalarHess (a - b) z i j = scalarHess a z i j - scalarHess b z i j := by
    simp only [scalarHess, he, partial_sub ((smoothPartial ha i).differentiable (by simp))
      ((smoothPartial hb i).differentiable (by simp))]
  rw [hessianLp, hessianLp, hessianLp, ← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (ae_of_all _ he')

theorem smoothGraph_sub {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {a b : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) :
    smoothGraph hH hd (a - b) (ha.sub hb) (hac.sub hbc) =
      smoothGraph hH hd a ha hac - smoothGraph hH hd b hb hbc := by
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  have he (i : X) : partialAt (a - b) i = partialAt a i - partialAt b i :=
    funext (partial_sub (ha.differentiable (by simp)) (hb.differentiable (by simp)) i)
  have hg (z : X → ℝ) : generator H (a - b) z = generator H a z - generator H b z := by
    simp only [generator, drift, classicalGrad, he, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib,
      partial_sub ((smoothPartial ha _).differentiable (by simp))
        ((smoothPartial hb _).differentiable (by simp))]
    abel
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (smoothWeakGrad (ha.sub hb) (hac.sub hbc)).1.toLp (a - b) =
      (smoothWeakGrad ha hac).1.toLp a - (smoothWeakGrad hb hbc).1.toLp b
    exact MemLp.toLp_sub _ _
  · funext i
    change ((smoothWeakGrad (ha.sub hb) (hac.sub hbc)).2.1 i).toLp
      (fun z => partialAt (a - b) i z) =
        ((smoothWeakGrad ha hac).2.1 i).toLp (fun z => partialAt a i z) -
          ((smoothWeakGrad hb hbc).2.1 i).toLp (fun z => partialAt b i z)
    have hmA : MemLp (partialAt a i) 2 (gibbsLaw H) := (smoothWeakGrad ha hac).2.1 i
    have hmB : MemLp (partialAt b i) 2 (gibbsLaw H) := (smoothWeakGrad hb hbc).2.1 i
    exact (MemLp.toLp_congr _ (hmA.sub hmB) (ae_of_all _ (congrFun (he i)))).trans
      (MemLp.toLp_sub hmA hmB)
  · change (generator_memLp hH (ha.sub hb) (hac.sub hbc)).toLp (generator H (a - b)) =
      (generator_memLp hH ha hac).toLp (generator H a) - (generator_memLp hH hb hbc).toLp (generator H b)
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_of_all _ hg)

end Phi44.Proofs.Bochner
