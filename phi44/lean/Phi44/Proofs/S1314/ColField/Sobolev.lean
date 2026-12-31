module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weak-gradient tests for the scalar resolvent

Bounded-derivative truncations give admissible tests for the fourth
moment. Bounded differentiable multipliers give the test at line 5218.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.ColField

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem bounded_apply_memLp {μ : Measure (X → ℝ)}
    {A : (X → ℝ) → ℂ →L[ℝ] ℂ} {f : (X → ℝ) → ℂ} {K : ℝ}
    (hA : AEStronglyMeasurable A μ) (hK : ∀ x, ‖A x‖ ≤ K)
    (hf : MemLp f 2 μ) : MemLp (fun x => A x (f x)) 2 μ := by
  have hc : Continuous (fun p : (ℂ →L[ℝ] ℂ) × ℂ => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine hf.of_le_mul (c := K) (hc.comp_aestronglyMeasurable (hA.prodMk hf.aestronglyMeasurable))
    (ae_of_all _ fun x => ?_)
  exact ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

omit [Fintype X] [DecidableEq X] in
private theorem tendsto_bounded_difference {μ : Measure (X → ℝ)}
    {a : ℕ → (X → ℝ) → ℂ} {f : (X → ℝ) → ℂ}
    (ha : ∀ n, MemLp (a n) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hf.toLp f)))
    {b : ℕ → (X → ℝ) → ℂ} {g : (X → ℝ) → ℂ}
    (hb : ∀ n, MemLp (b n) 2 μ) (hg : MemLp g 2 μ) {K : ℝ}
    (hK : ∀ n x, ‖b n x - g x‖ ≤ K * ‖a n x - f x‖) :
    Tendsto (fun n => (hb n).toLp (b n)) atTop (𝓝 (hg.toLp g)) := by
  have ht : Tendsto (fun n => ∫ x, ‖a n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hh := OneForm.tendstoIntegralNormSq (fun n => (ha n).sub hf)
      (MemLp.zero : MemLp (0 : (X → ℝ) → ℂ) 2 μ) (by
        simp only [MemLp.toLp_zero]
        have h' := h.sub (tendsto_const_nhds (x := hf.toLp f))
        rw [sub_self] at h'
        refine h'.congr fun n => ?_
        exact (MemLp.toLp_sub (ha n) hf).symm)
    simpa only [Pi.sub_apply, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero] using hh
  apply OneForm.tendstoLpOfIntegralSq hb hg
  refine squeeze_zero (g := fun n => K ^ 2 * ∫ x, ‖a n x - f x‖ ^ 2 ∂μ)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ?_
  · rw [← integral_const_mul]
    exact integral_mono (OneForm.integrableNormSq ((hb n).sub hg))
      ((OneForm.integrableNormSq ((ha n).sub hf)).const_mul _) fun x => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hK n x) _
  · simpa only [mul_zero] using ht.const_mul (K ^ 2)

public theorem weakGrad_chain {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (hzero : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ z, ‖fderiv ℝ F z‖ ≤ K)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) :
    IsWeakGrad (gibbsLaw H) (fun x => F (f x))
      (fun x i => fderiv ℝ F (f x) (G x i)) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hdf := hF.continuous_fderiv (by simp)
  have hLip : LipschitzWith K F :=
    lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp)) hK
  let P (f : (X → ℝ) → ℂ) (G : (X → ℝ) → X → ℂ) :=
    IsWeakGrad μ (fun x => F (f x)) (fun x i => fderiv ℝ F (f x) (G x i))
  refine Lift.weakGradDensity hH hD P ?_ ?_ hf
  · intro a ha hac
    have hm : MemLp a 2 μ := ha.continuous.memLp_of_hasCompactSupport hac
    have hp (i : X) : MemLp (partialAt a i) 2 μ :=
      (OneForm.smoothPartial ha i).continuous.memLp_of_hasCompactSupport (OneForm.compactPartial hac i)
    have hdiff := (hF.differentiable (by simp)).comp (ha.differentiable (by simp))
    have he (i : X) (x : X → ℝ) : partialAt (F ∘ a) i x =
        fderiv ℝ F (a x) (partialAt a i x) := by
      change fderiv ℝ (F ∘ a) x (Pi.single i 1) = _
      rw [fderiv_comp x ((hF.differentiable (by simp)) (a x)) (ha.differentiable (by simp) x)]
      rfl
    have hw := Lift.weakGradOfDifferentiable hH hD hdiff (hLip.comp_memLp hzero hm) fun i => by
      rw [show partialAt (F ∘ a) i = _ from funext (he i)]
      exact bounded_apply_memLp (hdf.comp_aestronglyMeasurable hm.aestronglyMeasurable)
        (fun _ => hK _) (hp i)
    change IsWeakGrad μ (F ∘ a) (fun x i => fderiv ℝ F (a x) (partialAt a i x))
    have hg : classicalGrad (F ∘ a) = fun x i => fderiv ℝ F (a x) (partialAt a i x) :=
      funext fun x => funext fun i => he i x
    exact hg ▸ hw
  · intro a V f G ha hV hf hG ht htG hw
    have hin := tendstoInMeasure_of_tendsto_Lp ht
    have hin' : TendstoInMeasure μ a atTop f :=
      hin.congr (fun n => (ha n).coeFn_toLp) hf.coeFn_toLp
    obtain ⟨q, hq, hqae⟩ := hin'.exists_seq_tendsto_ae
    have hM : MemLp (fun x => F (f x)) 2 μ := hLip.comp_memLp hzero hf
    have hB (i : X) : MemLp (fun x => fderiv ℝ F (f x) (G x i)) 2 μ :=
      bounded_apply_memLp (hdf.comp_aestronglyMeasurable hf.aestronglyMeasurable) (fun _ => hK _) (hG i)
    apply Lift.weakGradClosed hH hD (fun n => hw (q n)) hM hB
    · exact tendsto_bounded_difference (fun n => ha (q n)) hf (ht.comp hq.tendsto_atTop)
        (fun n => (hw (q n)).1) hM (fun n x => hLip.norm_sub_le _ _)
    · intro i
      let D (n : ℕ) (x : X → ℝ) := fderiv ℝ F (a (q n) x)
      have hDₙ (n : ℕ) : AEStronglyMeasurable (D n) μ :=
        hdf.comp_aestronglyMeasurable (ha (q n)).aestronglyMeasurable
      have hT (n : ℕ) : MemLp (fun x => D n x (G x i)) 2 μ :=
        bounded_apply_memLp (hDₙ n) (fun _ => hK _) (hG i)
      have hV' (n : ℕ) : MemLp (fun x => D n x (V (q n) x i - G x i)) 2 μ :=
        bounded_apply_memLp (hDₙ n) (fun _ => hK _) ((hV (q n) i).sub (hG i))
      have ht₀ := tendsto_bounded_difference (fun n => hV (q n) i) (hG i)
        ((htG i).comp hq.tendsto_atTop) hV' (MemLp.zero : MemLp (0 : (X → ℝ) → ℂ) 2 μ)
        (K := (K : ℝ)) fun n x => by
          rw [Pi.zero_apply, sub_zero]
          exact ((D n x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
      have ht₁ := OneForm.tendstoLpOfDominated hT (hB i)
        ((OneForm.integrableNormSq (hG i)).const_mul ((2 * (K : ℝ)) ^ 2)) ?_
        (hqae.mono fun x hx =>
          ((continuous_id.clm_apply continuous_const : Continuous (fun t : ℂ →L[ℝ] ℂ => t (G x i))).continuousAt.tendsto.comp
            (hdf.continuousAt.tendsto.comp hx)))
      · have ht' := ht₀.add ht₁
        simp only [MemLp.toLp_zero, zero_add, ← MemLp.toLp_add] at ht'
        refine ht'.congr (fun n => ?_)
        apply MemLp.toLp_congr
        exact ae_of_all _ fun x => by simp only [Pi.add_apply, map_sub, sub_add_cancel, D]
      · intro n
        exact ae_of_all _ fun x => by
          rw [← mul_pow]
          apply pow_le_pow_left₀ (norm_nonneg _)
          calc
            _ ≤ ‖D n x (G x i)‖ + ‖fderiv ℝ F (f x) (G x i)‖ := norm_sub_le _ _
            _ ≤ (K : ℝ) * ‖G x i‖ + (K : ℝ) * ‖G x i‖ :=
              add_le_add (((D n x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)))
                (((fderiv ℝ F (f x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)))
            _ = _ := by ring

omit [Fintype X] [DecidableEq X] in
private theorem bounded_mul_memLp {μ : Measure (X → ℝ)}
    {t f : (X → ℝ) → ℂ} {B : ℝ} (ht : AEStronglyMeasurable t μ)
    (hB : ∀ x, ‖t x‖ ≤ B) (hf : MemLp f 2 μ) :
    MemLp (fun x => t x * f x) 2 μ :=
  hf.of_le_mul (c := B) (ht.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_mul]; gcongr; exact hB x)

omit [Fintype X] [DecidableEq X] in
private theorem tendsto_bounded_mul {μ : Measure (X → ℝ)}
    {t : (X → ℝ) → ℂ} {B : ℝ} (ht : AEStronglyMeasurable t μ) (hB : ∀ x, ‖t x‖ ≤ B)
    {a : ℕ → (X → ℝ) → ℂ} {f : (X → ℝ) → ℂ}
    (ha : ∀ n, MemLp (a n) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun n => (bounded_mul_memLp ht hB (ha n)).toLp (fun x => t x * a n x)) atTop
      (𝓝 ((bounded_mul_memLp ht hB hf).toLp (fun x => t x * f x))) := by
  apply tendsto_bounded_difference ha hf h
  intro n x
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- A bounded differentiable multiplier with bounded partials obeys
the weak product rule on the scalar form domain. -/
public theorem weakGrad_bounded_mul {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {t : (X → ℝ) → ℂ} (ht : Differentiable ℝ t) (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B)
    (hDt : ∀ i, ∃ K : ℝ, ∀ x, ‖partialAt t i x‖ ≤ K)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) :
    IsWeakGrad (gibbsLaw H) (fun x => t x * f x)
      (fun x i => t x * G x i + partialAt t i x * f x) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  choose K hK using hDt
  have htM : AEStronglyMeasurable t μ := ht.continuous.aestronglyMeasurable
  have hDM (i : X) : AEStronglyMeasurable (partialAt t i) μ :=
    (measurable_fderiv_apply_const ℝ t (Pi.single i 1)).aestronglyMeasurable
  let P (f : (X → ℝ) → ℂ) (V : (X → ℝ) → X → ℂ) :=
    IsWeakGrad μ (fun x => t x * f x) (fun x i => t x * V x i + partialAt t i x * f x)
  refine Lift.weakGradDensity hH hD P ?_ ?_ hf
  · intro a ha hc
    have hm : MemLp a 2 μ := ha.continuous.memLp_of_hasCompactSupport hc
    have hpa (i : X) : MemLp (partialAt a i) 2 μ :=
      (OneForm.smoothPartial ha i).continuous.memLp_of_hasCompactSupport (OneForm.compactPartial hc i)
    have hdiff : Differentiable ℝ (fun x => t x * a x) := ht.mul (ha.differentiable (by simp))
    have he (i : X) (x : X → ℝ) : partialAt (fun x => t x * a x) i x =
        t x * partialAt a i x + partialAt t i x * a x := by
      change fderiv ℝ (t * a) x (Pi.single i 1) = _
      rw [((ht x).hasFDerivAt.mul ((ha.differentiable (by simp)) x).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, partialAt]
      ring
    have hw := Lift.weakGradOfDifferentiable hH hD hdiff (bounded_mul_memLp htM hB hm) fun i => by
      rw [show partialAt (fun x => t x * a x) i = _ from funext (he i)]
      exact (bounded_mul_memLp htM hB (hpa i)).add (bounded_mul_memLp (hDM i) (hK i) hm)
    have hg : classicalGrad (fun x => t x * a x) =
        fun x i => t x * classicalGrad a x i + partialAt t i x * a x :=
      funext fun x => funext fun i => he i x
    change IsWeakGrad μ (fun x => t x * a x) _
    exact hg ▸ hw
  · intro a V f G ha hV hf hG ht' htG hw
    have hM := bounded_mul_memLp htM hB hf
    have hPM (i : X) := (bounded_mul_memLp htM hB (hG i)).add
      (bounded_mul_memLp (hDM i) (hK i) hf)
    refine Lift.weakGradClosed hH hD hw hM hPM (tendsto_bounded_mul htM hB ha hf ht') ?_
    intro i
    have h₁ := tendsto_bounded_mul htM hB (fun n => hV n i) (hG i) (htG i)
    have h₂ := tendsto_bounded_mul (hDM i) (hK i) ha hf ht'
    have h := h₁.add h₂
    simp only [← MemLp.toLp_add] at h
    convert h using 1

end Phi44.Proofs.ColField
