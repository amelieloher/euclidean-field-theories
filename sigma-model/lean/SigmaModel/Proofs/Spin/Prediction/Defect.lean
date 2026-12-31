module

public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Spin.Prediction.Telescope
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Conditional defect estimates
L3317 and L3537–L3539. The weak divergence has zero mean in the Bayes
kernel, and averaging its error contracts the Lp norm.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem weak_mean_zero {S : Type} [Fintype S] {n : ℕ}
    {μ : Measure (Config S n)} {u : Config S n → S → Amb n}
    {f : Config S n → ℝ} (h : SpinWeakDivergence μ u f) :
    ∫ q, f q ∂μ = 0 := by
  have ht : SpinCOne (fun _ : S → Amb n => (1 : ℝ)) :=
    ⟨Set.univ, isOpen_univ, contDiff_const.contDiffOn, fun _ => Set.mem_univ _⟩
  have hh := (h.2.2.2 _ ht).2.2
  simpa [fderiv_const] using hh.symm

/-- A bounded scalar test with a weak divergence representation has a conditional
error equal to the conditional integral of the residual. -/
theorem conditional_difference {S : Type} [Fintype S] {n : ℕ}
    (μ : Measure (Config S n)) [IsProbabilityMeasure μ]
    (f err : Config S n → ℝ) (a : ℝ) (u : Config S n → S → Amb n)
    (hf : Integrable f μ) (herr : Integrable err μ)
    (h : SpinWeakDivergence μ u (fun q => f q - a - err q)) :
    ∫ q, (f q - a) ∂μ = ∫ q, err q ∂μ := by
  have hh := weak_mean_zero h
  have hfa : Integrable (fun q => f q - a) μ := hf.sub (integrable_const a)
  rw [integral_sub hfa herr] at hh
  linarith

/-- Jensen for a probability kernel in integrated form. -/
theorem conditional_lp {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (p : ℝ≥0) (hp : 1 ≤ p) (f : X × Y → E) (hf : StronglyMeasurable f)
    (hfi : ∀ x, Integrable (fun y => f (x,y)) (κ x))
    (A : ℝ) (_hA : 0 ≤ A) (hLp : SpinLpLe (μ ⊗ₘ κ) p f A) :
    SpinLpLe μ p (fun x => ∫ y, f (x,y) ∂κ x) A := by
  have hm := hf.integral_kernel_prod_right' (κ := κ)
  refine ⟨hm, ?_⟩
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp₀
  -- Jensen is applied to |f|^p on each fibre.
  have hmono : eLpNorm (fun x => ∫ y, f (x,y) ∂κ x) (p : ℝ≥0∞) μ ^ (p:ℝ) ≤
      eLpNorm f (p : ℝ≥0∞) (μ ⊗ₘ κ) ^ (p:ℝ) := by
    have hmeas : Measurable (fun z => ‖f z‖ₑ ^ (p : ℝ)) := by
      simpa only [ofReal_norm] using hf.norm.measurable.ennreal_ofReal.pow_const (p : ℝ)
    rw [eLpNorm_nnreal_pow_eq_lintegral hp₀.ne' hm.aestronglyMeasurable,
      eLpNorm_nnreal_pow_eq_lintegral hp₀.ne' hf.aestronglyMeasurable,
      Measure.lintegral_compProd hmeas]
    apply lintegral_mono
    intro x
    -- The fibrewise L1-to-Lp inequality is Hölder on a probability measure.
    have hmeas : AEStronglyMeasurable (fun y => f (x,y)) (κ x) :=
      (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have h := norm_integral_le_integral_norm (f := fun y => f (x,y)) (μ := κ x)
    have h1 : ‖∫ y, f (x,y) ∂κ x‖ₑ ≤
        eLpNorm (fun y => f (x,y)) 1 (κ x) := by
      rw [← ofReal_norm, eLpNorm_one_eq_lintegral_enorm]
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hfi x).norm (ae_of_all _ fun _ => norm_nonneg _)]
      simp_rw [ofReal_norm]
      exact hmeas
    have h2 := eLpNorm_le_eLpNorm_of_exponent_le (μ := κ x) (f := fun y => f (x,y))
      (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ p)
    have h3 := ENNReal.rpow_le_rpow (h1.trans h2) p.coe_nonneg
    rw [eLpNorm_nnreal_pow_eq_lintegral hp₀.ne' hmeas] at h3
    exact h3
  exact ((ENNReal.rpow_le_rpow_iff hp').1 hmono).trans hLp.2

theorem tensor_lp_coordinates {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p)
    (f : Ω → Tensor n l) (hf : StronglyMeasurable f) (C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ i : Fin l → Fin n, SpinLpLe μ p (fun x => f x i) C) :
    SpinLpLe μ p f ((Fintype.card (Fin l → Fin n) : ℝ)*C) := by
  refine ⟨hf,?_⟩
  calc
    eLpNorm f (p : ℝ≥0∞) μ ≤ eLpNorm (∑ i : Fin l → Fin n, fun x => ‖f x i‖) (p : ℝ≥0∞) μ := by
      apply eLpNorm_mono_real hf.aestronglyMeasurable
      intro x
      simp only [Finset.sum_apply, EuclideanSpace.norm_eq]
      apply (Real.sqrt_le_iff).2
      exact ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
    _ ≤ ∑ i : Fin l → Fin n, eLpNorm (fun x => ‖f x i‖) (p : ℝ≥0∞) μ :=
      eLpNorm_sum_le (by exact_mod_cast hp)
    _ ≤ ∑ _ : Fin l → Fin n, ENNReal.ofReal C := by
      apply Finset.sum_le_sum
      intro i _
      rw [eLpNorm_norm _ (h i).1.aestronglyMeasurable]
      exact (h i).2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem conditional_tensor_error {S S' : Type} [Fintype S] [Fintype S'] {n l : ℕ}
    (μ : Measure (Config S' n)) [IsProbabilityMeasure μ]
    (κ : Kernel (Config S' n) (Config S n)) [IsMarkovKernel κ]
    (p : ℝ≥0) (hp : 1 ≤ p) (f : Config S n → Tensor n l)
    (hf : StronglyMeasurable f) (hbound : ∃ A : ℝ, ∀ q, ‖f q‖ ≤ A)
    (Q : Config S' n → Tensor n l) (hQ : StronglyMeasurable Q) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ I : Fin l → Fin n, ∃ err : Config S' n × Config S n → ℝ,
      SpinLpLe (μ ⊗ₘ κ) p err C ∧
      ∀ V, ∃ u : Config S n → S → Amb n,
        SpinWeakDivergence (κ V) u (fun q => f q I - Q V I - err (V,q))) :
    SpinLpLe μ p (fun V => ∫ q, f q - Q V ∂κ V)
      ((Fintype.card (Fin l → Fin n) : ℝ)*C) := by
  obtain ⟨A,hA⟩ := hbound
  have hmeas : StronglyMeasurable (fun V => ∫ q, f q - Q V ∂κ V) :=
    ((hf.comp_measurable measurable_snd).sub
      (hQ.comp_measurable measurable_fst)).integral_kernel_prod_right'
  apply tensor_lp_coordinates μ p hp _ hmeas C hC
  intro I
  obtain ⟨err,herr,hweak⟩ := h I
  let π := EuclideanSpace.proj (𝕜 := ℝ) I
  have hfi : ∀ V, Integrable f (κ V) := fun V =>
    (integrable_const A).mono' hf.aestronglyMeasurable (ae_of_all _ hA)
  have hcoord (V : Config S' n) : Integrable (fun q => f q I) (κ V) :=
    π.integrable_comp (hfi V)
  have he (V : Config S' n) : Integrable (fun q => err (V,q)) (κ V) := by
    obtain ⟨u,hu⟩ := hweak V
    have h := ((hcoord V).sub (integrable_const (Q V I))).sub hu.2.1
    refine h.congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply]
    ring
  have hmean (V : Config S' n) :
      ∫ q, f q I - Q V I ∂κ V = ∫ q, err (V,q) ∂κ V := by
    obtain ⟨u,hu⟩ := hweak V
    exact conditional_difference (κ V) _ _ _ u (hcoord V) (he V) hu
  have hE := conditional_lp μ κ p hp err herr.1 he C hC herr
  have hEq : (fun V => (∫ q, f q - Q V ∂κ V) I) = fun V => ∫ q, err (V,q) ∂κ V := by
    funext V
    change π (∫ q, f q - Q V ∂κ V) = _
    calc
      _ = ∫ q, π (f q-Q V) ∂κ V :=
        (π.integral_comp_comm ((hfi V).sub (integrable_const (Q V)))).symm
      _ = _ := by
        have heq (q : Config S n) : π (f q-Q V) = f q I-Q V I := π.map_sub _ _
        simp_rw [heq]
        exact hmean V
  rwa [hEq]

theorem conditional_cutoff_error {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Y) (κ : Kernel Y X) [IsMarkovKernel κ]
    (p : ℝ≥0) (hp : 1 ≤ p) (f : X → E) (Q F : Y → E)
    (_hf : StronglyMeasurable f) (hQ : StronglyMeasurable Q) (hF : StronglyMeasurable F)
    (hfi : ∀ y, Integrable f (κ y)) (a A C T : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (ha : |a| ≤ A) (hQb : ∀ y, ‖Q y‖ ≤ A) (hFb : ∀ y, ‖F y‖ ≤ A)
    (s : Set Y) (hs : MeasurableSet s) (hgood : ∀ y ∉ s, Q y = a • F y)
    (htail : μ s ^ (p:ℝ)⁻¹ ≤ ENNReal.ofReal T)
    (hErr : SpinLpLe μ p (fun y => ∫ x, f x-Q y ∂κ y) C) :
    SpinLpLe μ p (fun y => ∫ x, f x-a • F y ∂κ y) (C+(A+A*A)*T) := by
  let err := fun y => Q y-a • F y
  have he : StronglyMeasurable err := hQ.sub (hF.const_smul _)
  have hpoint (y : Y) : ‖err y‖ ≤ s.indicator (fun _ => (A+A*A)) y := by
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      refine (norm_sub_le _ _).trans
        ((add_le_add (hQb y) (show ‖a • F y‖ ≤ A*A from ?_)).trans_eq (by ring))
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ha (hFb y) (norm_nonneg _) hA
    · simp [err,hgood y hy,Set.indicator_of_notMem hy]
  have hlp : SpinLpLe μ p err ((A+A*A)*T) := by
    refine ⟨he,(eLpNorm_mono_real he.aestronglyMeasurable hpoint).trans ?_⟩
    rw [eLpNorm_indicator_const hs.nullMeasurableSet
      (by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hp) : p ≠ 0)) ENNReal.coe_ne_top]
    rw [Real.enorm_of_nonneg (by positivity : 0 ≤ (A+A*A)), ENNReal.coe_toReal, one_div,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (A+A*A))]
    exact mul_le_mul_right htail _
  have hsum := lp_sub_triangle hp hC (by positivity : 0 ≤ (A+A*A)*T) hErr hlp
  have heq : (fun y => ∫ x, f x-a • F y ∂κ y) =
      (fun y => ∫ x, f x-Q y ∂κ y)+err := by
    funext y
    change (∫ x, f x - a • F y ∂κ y) = (∫ x, f x-Q y ∂κ y) + err y
    rw [integral_sub (hfi y) (integrable_const _), integral_sub (hfi y) (integrable_const _),
      integral_const,integral_const,probReal_univ,one_smul,one_smul]
    dsimp [err]
    abel
  rwa [heq]

end SigmaModel.SpinPredictionBounds
