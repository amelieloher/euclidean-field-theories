module

public import SigmaModel.Proofs.Entropy.KL.Variational
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Bounded exponential tests under product comparison (P2:L5355–5361)
-/

public section

open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltPositive

theorem exp_integral_pos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, f x ≤ M) : 0 < ∫ x, Real.exp (f x) ∂μ := by
  have h := EntropyKL.integrable_exp_bounded μ hf hM
  apply (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (f x)).le) h).2
  have he : Function.support (fun x => Real.exp (f x)) = Set.univ := by
    ext x
    simp [Function.mem_support, Real.exp_ne_zero]
  simp [he]

theorem log_integral_bounded {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : |Real.log (∫ x, Real.exp (f x) ∂μ)| ≤ M := by
  have hi := EntropyKL.integrable_exp_bounded μ hf (fun x => (le_abs_self _).trans (hM x))
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← Real.log_exp (-M)]
    apply Real.log_le_log (Real.exp_pos _)
    simpa using integral_mono (integrable_const (Real.exp (-M))) hi
      (fun x => Real.exp_le_exp.mpr (abs_le.mp (hM x)).1)
  · apply (Real.log_le_iff_le_exp (exp_integral_pos μ hf
      (fun x => (le_abs_self _).trans (hM x)))).2
    simpa using integral_mono hi (integrable_const (Real.exp M))
      (fun x => Real.exp_le_exp.mpr (abs_le.mp (hM x)).2)

theorem log_integral_product_le {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (a : ℝ) (h : Measure.pi ν ≤ ENNReal.ofReal (Real.exp a) • μ)
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Measurable (f i))
    (M : I → ℝ) (hM : ∀ i x, f i x ≤ M i) :
    (∑ i, Real.log (∫ x, Real.exp (f i x) ∂ν i)) ≤
      a + Real.log (∫ z, Real.exp (∑ i, f i (z i)) ∂μ) := by
  let F := fun z : ∀ i, X i => ∑ i, f i (z i)
  have hmF : Measurable F := measurable_sum _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have hbF : ∀ z, F z ≤ ∑ i, M i := fun z => sum_le_sum fun i _ => hM i (z i)
  have hi := (EntropyKL.integrable_exp_bounded μ hmF hbF).smul_measure
    (c := ENNReal.ofReal (Real.exp a)) ENNReal.ofReal_ne_top
  have hle := integral_mono_measure h (ae_of_all _ (fun z => (Real.exp_pos (F z)).le)) hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos a).le, smul_eq_mul] at hle
  have hp (i : I) : 0 < ∫ x, Real.exp (f i x) ∂ν i := exp_integral_pos _ (hf i) (hM i)
  have he : (∫ z, Real.exp (F z) ∂Measure.pi ν) =
      ∏ i, ∫ x, Real.exp (f i x) ∂ν i := by
    simp only [F, Real.exp_sum]
    exact integral_fintype_prod_eq_prod (μ := ν) (fun i x => Real.exp (f i x))
  rw [he] at hle
  have hlog := Real.log_le_log (prod_pos fun i _ => hp i) hle
  rwa [Real.log_prod (fun i _ => (hp i).ne'),
    Real.log_mul (Real.exp_ne_zero _) (exp_integral_pos μ hmF hbF).ne', Real.log_exp] at hlog

/-- Conditional Jensen for a specified posterior mean of a bounded real test. -/
theorem integral_exp_posterior_le {Ω S : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : Ω → S} (hF : Measurable F)
    {X : Ω → ℝ} {Y : S → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (Mx My : ℝ) (hbX : ∀ x, |X x| ≤ Mx) (hbY : ∀ y, |Y y| ≤ My)
    (hpost : ∀ B : Set S, MeasurableSet B →
      (∫ z in F ⁻¹' B, Y (F z) ∂P) = ∫ z in F ⁻¹' B, X z ∂P) :
    (∫ z, Real.exp (Y (F z)) ∂P) ≤ ∫ z, Real.exp (X z) ∂P := by
  let m : MeasurableSpace Ω := MeasurableSpace.comap F mS
  have hm : m ≤ mΩ := hF.comap_le
  have hYm : @Measurable Ω ℝ m _ (Y ∘ F) := hY.comp (Measurable.of_comap_le le_rfl)
  have hYi := @EntropyKL.integrable_bounded Ω mΩ P inferInstance _ _
    (hY.comp hF) (fun z => hbY (F z))
  have hXi := @EntropyKL.integrable_bounded Ω mΩ P inferInstance _ _ hX hbX
  have heXi := @EntropyKL.integrable_exp_bounded Ω mΩ P inferInstance _ _ hX
    (fun z => (le_abs_self _).trans (hbX z))
  have heYi := @EntropyKL.integrable_exp_bounded Ω mΩ P inferInstance _ _ (hY.comp hF)
    (fun z => (le_abs_self _).trans (hbY (F z)))
  have h := ae_eq_condExp_of_forall_setIntegral_eq hm hXi (fun B _ _ => hYi.integrableOn)
    (fun B hB _ => by obtain ⟨A, hA, rfl⟩ := hB; exact hpost A hA)
    hYm.stronglyMeasurable.aestronglyMeasurable
  have hj := ConvexOn.map_condExp_le_univ hm convexOn_exp
    Real.continuous_exp.lowerSemicontinuous hXi heXi
  have hh : (fun z => Real.exp (Y (F z))) ≤ᵐ[P] P[Real.exp ∘ X | m] :=
    (h.fun_comp Real.exp).le.trans hj
  exact (integral_mono_ae heYi integrable_condExp hh).trans_eq (integral_condExp hm)

/-- Product comparison inside the logarithm, followed by the entropy inequality. -/
theorem sum_log_mgf_le_of_domination {W I : Type*} [MeasurableSpace W] [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (ρ ρT : Measure W) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρT]
    (hkl : klDiv ρT ρ ≠ ∞) (κ : Kernel W W) [IsMarkovKernel κ] (hκ : κ ∘ₘ ρ = ρ)
    (π : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (π i)]
    (read : W → ∀ i, X i) (hread : Measurable read)
    (a : ℝ) (hdom : ∀ w, Measure.pi (fun i => π i w) ≤
      ENNReal.ofReal (Real.exp a) • (κ w).map read)
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Measurable (f i))
    (M : I → ℝ) (hM : ∀ i x, |f i x| ≤ M i) :
    (∑ i, ∫ w, Real.log (∫ x, Real.exp (f i x) ∂π i w) ∂ρT) ≤
      Real.log (∫ z, Real.exp (∑ i, f i (read z i)) ∂ρ) + (klDiv ρT ρ).toReal + a := by
  let F := fun z : W => ∑ i, f i (read z i)
  let L := fun w => Real.log (∫ z, Real.exp (F z) ∂κ w)
  have hF : Measurable F := measurable_sum _ fun i _ =>
    (hf i).comp ((measurable_pi_apply i).comp hread)
  have hbF : ∀ z, |F z| ≤ ∑ i, M i := fun z =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hM i _)
  have hL : Measurable L :=
    ((hF.exp.stronglyMeasurable.integral_kernel (κ := κ)).measurable).log
  have hbL w : |L w| ≤ ∑ i, M i := log_integral_bounded (κ w) hF hbF
  have hLi (i : I) : Integrable (fun w => Real.log (∫ x, Real.exp (f i x) ∂π i w)) ρT :=
    EntropyKL.integrable_bounded ρT
      (((hf i).exp.stronglyMeasurable.integral_kernel (κ := π i)).measurable.log)
      (fun w => log_integral_bounded (π i w) (hf i) (hM i))
  have hrow (w : W) :
      (∑ i, Real.log (∫ x, Real.exp (f i x) ∂π i w)) ≤ a + L w := by
    have : IsProbabilityMeasure ((κ w).map read) :=
      (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).mpr inferInstance
    refine (log_integral_product_le ((κ w).map read) (fun i => π i w) a (hdom w) f hf M
      (fun i x => (le_abs_self _).trans (hM i x))).trans_eq ?_
    rw [integral_map (f := fun z => Real.exp (∑ i, f i (z i))) hread.aemeasurable]
    exact (measurable_sum _ fun i _ => (hf i).comp (measurable_pi_apply i)).exp.aestronglyMeasurable
  have hiL := EntropyKL.integrable_bounded ρT hL hbL
  have h₁ := integral_mono (integrable_finsetSum _ (fun i _ => hLi i))
    ((integrable_const a).add hiL) hrow
  rw [integral_finsetSum _ (fun i _ => hLi i)] at h₁
  simp only [Pi.add_apply] at h₁
  rw [integral_add (integrable_const a) hiL] at h₁
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h₁
  have h₂ := EntropyKL.variational ρT ρ hkl L _ hL hbL
  have he : (∫ w, Real.exp (L w) ∂ρ) = ∫ z, Real.exp (F z) ∂ρ := by
    have hp w : 0 < ∫ z, Real.exp (F z) ∂κ w :=
      exp_integral_pos (κ w) hF fun z => (le_abs_self _).trans (hbF z)
    have hcomp := Measure.integral_compProd (μ := ρ) (κ := κ) (f := fun z => Real.exp (F z.2))
      (EntropyKL.integrable_exp_bounded (ρ ⊗ₘ κ) (hF.comp measurable_snd)
        fun z => (le_abs_self _).trans (hbF z.2))
    rw [← integral_map (f := fun z => Real.exp (F z)) measurable_snd.aemeasurable
      hF.exp.aestronglyMeasurable, ← Measure.snd, Measure.snd_compProd, hκ] at hcomp
    simp only [L, Real.exp_log (hp _)]
    exact hcomp.symm
  rw [he] at h₂
  linarith

theorem log_mgf_le_add_of_pointwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : ∀ ω, f ω ≤ Mf) (hMg : ∀ ω, g ω ≤ Mg)
    (a : ℝ) (hfg : ∀ ω, f ω ≤ g ω + a) :
    Real.log (∫ ω, Real.exp (f ω) ∂μ) ≤ Real.log (∫ ω, Real.exp (g ω) ∂μ) + a := by
  have h := integral_mono (EntropyKL.integrable_exp_bounded μ hf hMf)
    ((EntropyKL.integrable_exp_bounded μ hg hMg).mul_const (Real.exp a))
    fun ω => by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hfg ω)
  rw [integral_mul_const] at h
  have hlog := Real.log_le_log (exp_integral_pos μ hf hMf) h
  rwa [Real.log_mul (exp_integral_pos μ hg hMg).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog

end SigmaModel.TiltPositive
