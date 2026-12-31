module

public import Phi44.Defs.S12.Forward
public import Phi44.Proofs.S12.OneForm.WeightedApproximation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Approximation and closedness for the distributional gradient in (e.lift). -/

open Filter MeasureTheory
open scoped ContDiff ComplexConjugate Topology

namespace Phi44.Proofs.Lift

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Every sequentially closed property of the weighted Sobolev graph that holds on
smooth compactly supported functions holds throughout the graph. -/
public theorem weakGradDensity {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    (P : ((X → ℝ) → ℂ) → ((X → ℝ) → X → ℂ) → Prop)
    (hs : ∀ a, ContDiff ℝ ∞ a → HasCompactSupport a → P a (classicalGrad a))
    (hl : ∀ {a : ℕ → (X → ℝ) → ℂ} {G : ℕ → (X → ℝ) → X → ℂ}
      {f : (X → ℝ) → ℂ} {v : (X → ℝ) → X → ℂ},
      ∀ (ha : ∀ n, MemLp (a n) 2 (gibbsLaw H))
        (hG : ∀ n i, MemLp (fun z => G n z i) 2 (gibbsLaw H))
        (hf : MemLp f 2 (gibbsLaw H)) (hv : ∀ i, MemLp (fun z => v z i) 2 (gibbsLaw H)),
      Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hf.toLp f)) →
      (∀ i, Tendsto (fun n => (hG n i).toLp (fun z => G n z i)) atTop
        (𝓝 ((hv i).toLp (fun z => v z i)))) →
      (∀ n, P (a n) (G n)) → P f v)
    {f : (X → ℝ) → ℂ} {v : (X → ℝ) → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f v) : P f v := by
  let μ := gibbsLaw H
  have hcpt {a : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGrad μ a G)
      (hac : HasCompactSupport a) (hGc : ∀ i, HasCompactSupport (fun z => G z i)) : P a G := by
    let ρ := fun n => (mollifier n).normed (volume : Measure (X → ℝ))
    have haV := gibbsMemLpCompact hH hd ha.1 hac
    have hGV (i : X) := gibbsMemLpCompact hH hd (ha.2.1 i) (hGc i)
    obtain ⟨han, _, hta⟩ := compactMollifyLimit (p := fun _ => 1) hH hd
      continuous_const haV hac
    choose hGn _ htG using fun i => compactMollifyLimit (p := fun _ => 1) hH hd
      continuous_const (hGV i) (hGc i)
    have hρs (n : ℕ) : ContDiff ℝ ∞ (ρ n) := (mollifier n).contDiff_normed
    have hρc (n : ℕ) : HasCompactSupport (ρ n) := (mollifier n).hasCompactSupport_normed
    have haL := haV.locallyIntegrable (by norm_num)
    apply hl (a := fun n => mollify (ρ n) a)
      (G := fun n z i => mollify (ρ n) (fun y => G y i) z)
      (by simpa only [one_smul, ρ] using han)
      (fun n i => by simpa only [one_smul, ρ] using hGn i n) ha.1 ha.2.1
    · simpa only [one_smul, ρ] using hta
    · intro i
      simpa only [one_smul, ρ] using htG i
    · intro n
      have h := hs _ (mollifySmooth (hρs n) (hρc n) haL) (mollifyCompact (hρc n) hac)
      have he : classicalGrad (mollify (ρ n) a) =
          fun z i => mollify (ρ n) (fun y => G y i) z :=
        funext fun z => funext fun i => mollifyPartial (hρs n) (hρc n) haL ha i z
      exact he ▸ h
  let A (n : ℕ) z := cutoff n z • f z
  let B (n : ℕ) z i := cutoff n z • v z i + partialAt (cutoff n) i z • f z
  have hN (n : ℕ) : IsWeakGrad μ (A n) (B n) :=
    weakGradCutoff hH hd hf (cutoffSmooth n) (cutoffCompact n)
  refine hl (fun n => (hN n).1) (fun n => (hN n).2.1) hf.1 hf.2.1 (cutoffL2 hf.1) ?_ ?_
  · intro i
    have ht := (cutoffL2 (hf.2.1 i)).add (cutoffDerivativeL2 hf.1 i)
    simp only [← MemLp.toLp_add, add_zero, B] at ht ⊢
    exact ht
  · intro n
    exact hcpt (hN n) (cutoffCompact n).smul_right fun i =>
      (cutoffCompact n).smul_right.add (compactPartial (cutoffCompact n) i).smul_right

omit [DecidableEq X] in
private theorem testPairing {H ψ : (X → ℝ) → ℝ}
    (hd : HasGibbsDensity H) (hH : Continuous H) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ t : (X → ℝ) → ℂ, MemLp t 2 (gibbsLaw H) ∧
      ∀ {a : (X → ℝ) → ℂ}, MemLp a 2 (gibbsLaw H) →
        Integrable (fun z => a z * (ψ z : ℂ)) volume ∧
        (∫ z, a z * (ψ z : ℂ)) = ∫ z, conj (t z) * a z ∂gibbsLaw H := by
  let Z := ∫ z, Real.exp (-H z)
  let t (z : X → ℝ) : ℂ := (Z * Real.exp (H z) * ψ z : ℝ)
  have ht : Continuous t := Complex.continuous_ofReal.comp ((continuous_const.mul hH.rexp).mul hψ)
  have htc : HasCompactSupport t :=
    hc.mul_left.comp_left Complex.ofReal_zero
  have := hd.isProbabilityMeasure
  have htL : MemLp t 2 (gibbsLaw H) := ht.memLp_of_hasCompactSupport htc
  refine ⟨t, htL, fun {a} ha => ?_⟩
  have hi := integrableInner htL ha
  have he (z : X → ℝ) : Real.exp (-H z) • (conj (t z) * a z) =
      Z • (a z * (ψ z : ℂ)) := by
    change Real.exp (-H z) • (conj ((Z * Real.exp (H z) * ψ z : ℝ) : ℂ) * a z) = _
    have hr : Real.exp (-H z) * (Z * Real.exp (H z) * ψ z) = Z * ψ z := by
      calc
        _ = (Real.exp (-H z) * Real.exp (H z)) * (Z * ψ z) := by ring
        _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [Complex.conj_ofReal, Complex.real_smul, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, hr, Complex.ofReal_mul]
    ring
  have hi' := (integrable_tilted_iff hd.1 _).mp hi
  simp_rw [he] at hi'
  refine ⟨(integrable_fun_smul_iff hd.2.ne' _).mp hi', ?_⟩
  rw [gibbsLaw, integral_tilted]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [div_eq_inv_mul, ← smul_smul, he, smul_smul, inv_mul_cancel₀ hd.2.ne', one_smul]

/-- The weighted (L^2) graph of the distributional gradient is closed. -/
public theorem weakGradClosed {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {a : ℕ → (X → ℝ) → ℂ} {G : ℕ → (X → ℝ) → X → ℂ}
    {f : (X → ℝ) → ℂ} {v : (X → ℝ) → X → ℂ}
    (ha : ∀ n, IsWeakGrad (gibbsLaw H) (a n) (G n))
    (hf : MemLp f 2 (gibbsLaw H)) (hv : ∀ i, MemLp (fun z => v z i) 2 (gibbsLaw H))
    (htf : Tendsto (fun n => (ha n).1.toLp (a n)) atTop (𝓝 (hf.toLp f)))
    (htv : ∀ i, Tendsto (fun n => ((ha n).2.1 i).toLp (fun z => G n z i)) atTop
      (𝓝 ((hv i).toLp (fun z => v z i)))) : IsWeakGrad (gibbsLaw H) f v := by
  refine ⟨hf, hv, fun ψ hψ hψc i => ?_⟩
  obtain ⟨t, ht, htP⟩ := testPairing hd hH (smoothPartial hψ i).continuous (compactPartial hψc i)
  obtain ⟨s, hs, hsP⟩ := testPairing hd hH hψ.continuous hψc
  have h₁ := tendstoIntegralInner (fun _ => ht) (fun n => (ha n).1) ht hf
    tendsto_const_nhds htf
  have h₂ := tendstoIntegralInner (fun _ => hs) (fun n => (ha n).2.1 i) hs (hv i)
    tendsto_const_nhds (htv i)
  rw [← (htP hf).2] at h₁
  rw [← (hsP (hv i)).2] at h₂
  have h₁' := h₁.congr' (Eventually.of_forall fun n => ((htP (ha n).1).2).symm)
  have h₂' := h₂.neg.congr' (Eventually.of_forall fun n => by rw [← (hsP ((ha n).2.1 i)).2])
  exact ⟨(htP hf).1, (hsP (hv i)).1, tendsto_nhds_unique h₁'
    (h₂'.congr' (Eventually.of_forall fun n => ((ha n).2.2 ψ hψ hψc i).2.2.symm))⟩

/-- A differentiable function and its classical partials give a weak gradient
as soon as they are square integrable for the Gibbs law. -/
public theorem weakGradOfDifferentiable {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {f : (X → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hfL : MemLp f 2 (gibbsLaw H))
    (hvL : ∀ i, MemLp (partialAt f i) 2 (gibbsLaw H)) :
    IsWeakGrad (gibbsLaw H) f (classicalGrad f) := by
  refine ⟨hfL, hvL, fun ψ hψ hψc i => ?_⟩
  obtain ⟨_, _, htP⟩ := testPairing hd hH (smoothPartial hψ i).continuous (compactPartial hψc i)
  obtain ⟨_, _, hsP⟩ := testPairing hd hH hψ.continuous hψc
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (X → ℝ)))
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip)
    (v := Pi.single i 1) (f := f) (g := ψ)
  have he (r : ℝ) (z : ℂ) : r • z = z * (r : ℂ) := by rw [Complex.real_smul, mul_comm]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, he] at h
  exact ⟨(htP hfL).1, (hsP (hvL i)).1,
    h (hsP (hvL i)).1 (htP hfL).1 (hsP hfL).1
      (fun z _ => hf z) (fun z _ => hψ.differentiable (by simp) z)⟩

omit [DecidableEq X] in
public theorem hasExpGradientOfCompact {a : (X → ℝ) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) : HasExpGradientC a := by
  have hc' := hc.fderiv ℝ
  obtain ⟨K, hK⟩ := (hc'.isCompact.image (ha.continuous_fderiv (by simp)).norm).bddAbove
  refine ⟨ha.of_le (by simp), max 0 K, 0, fun z => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  by_cases hz : fderiv ℝ a z = 0
  · rw [hz, norm_zero]
    exact le_max_left _ _
  · exact (hK (Set.mem_image_of_mem _ (subset_tsupport _ hz))).trans (le_max_right _ _)

end Phi44.Proofs.Lift
