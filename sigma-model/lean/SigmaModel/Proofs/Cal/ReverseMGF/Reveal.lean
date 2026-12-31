module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Concentration by revealing coordinates, for `CalReverseMGF` (P2:L4756–4777)

General lemmas, without the hypotheses of `CalReverseMGF`. The conditional means of a bounded function
given more and more of a sample form a martingale; if, given what is already revealed, the next
conditional mean stays in an interval of length `d`, one step costs a factor `exp (t²d²/8)`.
The conditional laws are kernels which disintegrate the law, so no conditional expectation of
`Mathlib` is used.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReverseMGF

/-- Hoeffding's lemma for a variable with values in an interval of length `d`. -/
theorem integral_exp_centred_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : AEMeasurable X μ) (lo d : ℝ)
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc lo (lo+d)) (t : ℝ) :
    ∫ ω, Real.exp (t*(X ω - ∫ x, X x ∂μ)) ∂μ ≤ Real.exp (t^2*d^2/8) := by
  have hs := hasSubgaussianMGF_of_mem_Icc hX h
  refine (hs.mgf_le t).trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [add_sub_cancel_left, Real.norm_eq_abs, div_pow, sq_abs]
  ring

section Step

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- The disintegration formula for a bounded function of the revealed part and the sample. -/
theorem integral_disintegrate (ν : Measure Ω) [IsProbabilityMeasure ν] (r : Ω → A)
    (hr : Measurable r) (K : Kernel A Ω) [IsMarkovKernel K]
    (hK : ν.map (fun ω => (r ω, ω)) = (ν.map r) ⊗ₘ K)
    (f : A → Ω → ℝ) (hf : Measurable (Function.uncurry f)) (M : ℝ) (hM : ∀ a ω, |f a ω| ≤ M) :
    ∫ ω, f (r ω) ω ∂ν = ∫ a, ∫ ω, f a ω ∂K a ∂(ν.map r) := by
  have hpair : Measurable fun ω => (r ω, ω) := hr.prodMk measurable_id
  have hint : Integrable (Function.uncurry f) ((ν.map r) ⊗ₘ K) :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hM _ _)
  have h1 : ∫ z, Function.uncurry f z ∂(ν.map (fun ω => (r ω, ω))) = ∫ ω, f (r ω) ω ∂ν :=
    integral_map hpair.aemeasurable hf.aestronglyMeasurable
  rw [← h1, hK, Measure.integral_compProd hint]
  rfl

/-- The mean of a bounded measurable function under a Markov kernel is measurable and bounded. -/
theorem measurable_mean (K : Kernel A Ω) [IsMarkovKernel K] (g : Ω → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ ω, |g ω| ≤ M) :
    Measurable (fun a => ∫ x, g x ∂K a) ∧ ∀ a, |∫ x, g x ∂K a| ≤ M := by
  refine ⟨(hg.stronglyMeasurable.integral_kernel (κ := K)).measurable, fun a => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := K a) (f := g) (C := M)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  simpa using h

variable {A' : Type*} [MeasurableSpace A']

/-- The conditional means form a martingale: revealing more and then averaging over what was
revealed in addition gives the earlier conditional mean. -/
theorem mean_tower (ν : Measure Ω) [IsProbabilityMeasure ν] (r : Ω → A) (r' : Ω → A') (p : A' → A)
    (hr : Measurable r) (hr' : Measurable r') (hp : Measurable p) (hpr : ∀ ω, p (r' ω) = r ω)
    (K : Kernel A Ω) [IsMarkovKernel K] (K' : Kernel A' Ω) [IsMarkovKernel K']
    (hK : ν.map (fun ω => (r ω, ω)) = (ν.map r) ⊗ₘ K)
    (hK' : ν.map (fun ω => (r' ω, ω)) = (ν.map r') ⊗ₘ K')
    (g : Ω → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ ω, |g ω| ≤ M) :
    (fun a => ∫ x, g x ∂K a) =ᵐ[ν.map r] fun a => ∫ ω, ∫ x, g x ∂K' (r' ω) ∂K a := by
  obtain ⟨hG, hGb⟩ := measurable_mean K g hg M hM
  obtain ⟨hG', hG'b⟩ := measurable_mean K' g hg M hM
  have hGr : Measurable fun ω => ∫ x, g x ∂K' (r' ω) := hG'.comp hr'
  obtain ⟨hH, hHb⟩ := measurable_mean K (fun ω => ∫ x, g x ∂K' (r' ω)) hGr M
    fun ω => hG'b _
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (Integrable.of_bound hG.aestronglyMeasurable M
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hGb a))
    (Integrable.of_bound hH.aestronglyMeasurable M
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hHb a))
    fun S hS _ => ?_
  classical
  let χ : A → ℝ := S.indicator 1
  have hχ : Measurable χ := measurable_const.indicator hS
  have hχb : ∀ a, |χ a| ≤ 1 := fun a => by
    by_cases ha : a ∈ S <;> simp [χ, ha]
  have hM0 : ∀ ω : Ω, 0 ≤ M := fun ω => (abs_nonneg _).trans (hM ω)
  have hb : ∀ (a : A) (ω : Ω) (u : ℝ), |u| ≤ M → |χ a * u| ≤ M := fun a ω u hu => by
    rw [abs_mul]
    exact (mul_le_mul (hχb a) hu (abs_nonneg _) zero_le_one).trans (one_mul M).le
  have hset : ∀ F : A → ℝ, ∫ a in S, F a ∂(ν.map r) = ∫ a, χ a * F a ∂(ν.map r) := by
    intro F
    rw [← integral_indicator hS]
    congr 1
    funext a
    by_cases ha : a ∈ S <;> simp [χ, ha]
  have h1 : ∫ ω, χ (r ω) * g ω ∂ν = ∫ a, χ a * ∫ x, g x ∂K a ∂(ν.map r) := by
    rw [integral_disintegrate ν r hr K hK (fun a ω => χ a * g ω)
      ((hχ.comp measurable_fst).mul (hg.comp measurable_snd)) M
      fun a ω => hb a ω _ (hM ω)]
    simp only [integral_const_mul]
  have h2 : ∫ ω, χ (r ω) * ∫ x, g x ∂K' (r' ω) ∂ν =
      ∫ a, χ a * ∫ ω, ∫ x, g x ∂K' (r' ω) ∂K a ∂(ν.map r) := by
    rw [integral_disintegrate ν r hr K hK (fun a ω => χ a * ∫ x, g x ∂K' (r' ω))
      ((hχ.comp measurable_fst).mul (hGr.comp measurable_snd)) M
      fun a ω => hb a ω _ (hG'b _)]
    simp only [integral_const_mul]
  have h3 : ∫ ω, χ (r ω) * ∫ x, g x ∂K' (r' ω) ∂ν = ∫ ω, χ (r ω) * g ω ∂ν := by
    have hf : Measurable fun a' => χ (p a') * ∫ x, g x ∂K' a' := (hχ.comp hp).mul hG'
    have h4 : ∫ ω, χ (r ω) * ∫ x, g x ∂K' (r' ω) ∂ν =
        ∫ a', χ (p a') * ∫ x, g x ∂K' a' ∂(ν.map r') := by
      rw [integral_map hr'.aemeasurable hf.aestronglyMeasurable]
      simp only [hpr]
    have h5 : ∫ ω, χ (p (r' ω)) * g ω ∂ν = ∫ a', χ (p a') * ∫ x, g x ∂K' a' ∂(ν.map r') := by
      rw [integral_disintegrate ν r' hr' K' hK' (fun a' ω => χ (p a') * g ω)
        (((hχ.comp hp).comp measurable_fst).mul (hg.comp measurable_snd)) M
        fun a' ω => hb _ ω _ (hM ω)]
      simp only [integral_const_mul]
    rw [h4, ← h5]
    simp only [hpr]
  rw [hset, hset, ← h1, ← h2, h3]

/-- One step of the revelation. -/
theorem integral_exp_reveal_step (ν : Measure Ω) [IsProbabilityMeasure ν] (r : Ω → A)
    (r' : Ω → A') (p : A' → A) (hr : Measurable r) (hr' : Measurable r') (hp : Measurable p)
    (hpr : ∀ ω, p (r' ω) = r ω)
    (K : Kernel A Ω) [IsMarkovKernel K] (K' : Kernel A' Ω) [IsMarkovKernel K']
    (hK : ν.map (fun ω => (r ω, ω)) = (ν.map r) ⊗ₘ K)
    (hK' : ν.map (fun ω => (r' ω, ω)) = (ν.map r') ⊗ₘ K')
    (g : Ω → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ ω, |g ω| ≤ M) (d : ℝ)
    (hosc : ∀ᵐ a ∂ν.map r, ∃ lo, ∀ᵐ ω ∂K a, ∫ x, g x ∂K' (r' ω) ∈ Set.Icc lo (lo+d))
    (c t : ℝ) :
    ∫ ω, Real.exp (t*((∫ x, g x ∂K' (r' ω)) - c)) ∂ν ≤
      Real.exp (t^2*d^2/8) * ∫ ω, Real.exp (t*((∫ x, g x ∂K (r ω)) - c)) ∂ν := by
  obtain ⟨hG, hGb⟩ := measurable_mean K g hg M hM
  obtain ⟨hG', hG'b⟩ := measurable_mean K' g hg M hM
  have hGr : Measurable fun ω => ∫ x, g x ∂K' (r' ω) := hG'.comp hr'
  have hexpb : ∀ u : ℝ, abs u ≤ M →
      abs (Real.exp (t*(u - c))) ≤ Real.exp (abs t * (M + abs c)) := by
    intro u hu
    rw [Real.abs_exp]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
  have hm1 : Measurable fun ω => Real.exp (t*((∫ x, g x ∂K' (r' ω)) - c)) :=
    Real.measurable_exp.comp ((hGr.sub_const c).const_mul t)
  have hm2 : Measurable fun a => Real.exp (t*((∫ x, g x ∂K a) - c)) :=
    Real.measurable_exp.comp ((hG.sub_const c).const_mul t)
  rw [integral_disintegrate ν r hr K hK (fun _ ω => Real.exp (t*((∫ x, g x ∂K' (r' ω)) - c)))
    (hm1.comp measurable_snd) _ fun _ ω => hexpb _ (hG'b _)]
  have hRHS : ∫ ω, Real.exp (t*((∫ x, g x ∂K (r ω)) - c)) ∂ν =
      ∫ a, Real.exp (t*((∫ x, g x ∂K a) - c)) ∂(ν.map r) :=
    (integral_map hr.aemeasurable hm2.aestronglyMeasurable).symm
  rw [hRHS, ← integral_const_mul]
  have hint : Integrable (fun a => Real.exp (t*((∫ x, g x ∂K a) - c))) (ν.map r) :=
    Integrable.of_bound hm2.aestronglyMeasurable _
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hexpb _ (hGb a))
  refine integral_mono_of_nonneg (ae_of_all _ fun a => integral_nonneg fun ω =>
    (Real.exp_pos _).le) (hint.const_mul _) ?_
  filter_upwards [hosc, mean_tower ν r r' p hr hr' hp hpr K K' hK hK' g hg M hM] with a ha hmart
  obtain ⟨lo, hlo⟩ := ha
  have hsplit : ∀ ω, Real.exp (t*((∫ x, g x ∂K' (r' ω)) - c)) =
      Real.exp (t*((∫ x, g x ∂K a) - c)) *
        Real.exp (t*((∫ x, g x ∂K' (r' ω)) - ∫ ω', ∫ x, g x ∂K' (r' ω') ∂K a)) := by
    intro ω
    rw [← Real.exp_add, ← hmart]
    congr 1
    ring
  simp only [hsplit]
  rw [integral_const_mul, mul_comm (Real.exp (t^2*d^2/8))]
  exact mul_le_mul_of_nonneg_left
    (integral_exp_centred_le (K a) _ hGr.aemeasurable lo d hlo t) (Real.exp_pos _).le

end Step

/-- A Schur test: bounds for the rows and the columns of a nonnegative matrix control the sum of
the squares of the column sums. -/
theorem sum_sq_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → κ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (C D : ℝ) (hC : 0 ≤ C) (hcol : ∀ j, ∑ i, w i j ≤ C)
    (hrow : ∀ i, ∑ j, w i j ≤ D) :
    ∑ j, (∑ i, w i j)^2 ≤ C * D * Fintype.card ι := by
  calc ∑ j, (∑ i, w i j)^2 ≤ ∑ j, C * ∑ i, w i j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hcol j) (Finset.sum_nonneg fun i _ => hw i j)
    _ = C * ∑ i, ∑ j, w i j := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C * ∑ _i : ι, D := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) hC
    _ = C * D * Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end SigmaModel.CalReverseMGF
