module

public import SigmaModel.Proofs.Spin.SameAncestor.ConditionalL2
public import SigmaModel.Proofs.Spin.Prediction.Bayes

/-! The conditional variance identity and stability of squared moments, L3747–L3755. -/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory ProbabilityTheory SpinSameAncestor SpinPredictionBounds
open scoped RealInnerProductSpace ENNReal NNReal

/-- Conditional variance decomposition on a single fibre. -/
theorem fibre_variance {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) =
      spinContractedCovariance μ f f + ‖∫ x, f x ∂μ‖^2 := by
  let a := ∫ x, f x ∂μ
  have hff := (integral_inner_bound hf hf).1
  have hfa := (integral_inner_bound hf (memLp_const a)).1
  have haf := (integral_inner_bound (memLp_const a) hf).1
  have haa := (integral_inner_bound (memLp_const a) (memLp_const a : MemLp (fun _ : Ω => a) 2 μ)).1
  have he : (fun x => inner ℝ (f x-a) (f x-a)) = fun x =>
      inner ℝ (f x) (f x) - inner ℝ (f x) a - inner ℝ a (f x) + inner ℝ a a := by
    funext x
    simp only [inner_sub_left, inner_sub_right]
    ring
  unfold spinContractedCovariance
  change _ = (∫ x, inner ℝ (f x-a) (f x-a) ∂μ) + _
  rw [he]
  change _ = (∫ x, (((fun z => inner ℝ (f z) (f z)) -
    (fun z => inner ℝ (f z) a)) - (fun z => inner ℝ a (f z))) x + inner ℝ a a ∂μ) + _
  rw [integral_add ((hff.sub hfa).sub haf) haa]
  simp only [Pi.sub_apply]
  have hdiff : Integrable (fun z => inner ℝ (f z) (f z) - inner ℝ (f z) a) μ :=
    hff.sub hfa
  rw [integral_sub hdiff haf, integral_sub hff hfa]
  have h₁ : (∫ x, inner ℝ (f x) a ∂μ) = inner ℝ a a := by
    rw [show (fun x => inner ℝ (f x) a) = fun x => inner ℝ a (f x) from
      funext fun x => real_inner_comm _ _]
    rw [← integral_inner (hf.integrable (by norm_num))]
  have h₂ : (∫ x, inner ℝ a (f x) ∂μ) = inner ℝ a a := by
    rw [← integral_inner (hf.integrable (by norm_num))]
  rw [h₁,h₂, integral_const,probReal_univ,one_smul]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- For bounded measurable tests, the averaged conditional variance plus the
squared norm of the mean equals the original squared moment. -/
theorem kernel_variance {S T E : Type} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure S) [IsProbabilityMeasure μ] (π : Kernel S T) [IsMarkovKernel π]
    (ν : Measure T) (hν : (μ ⊗ₘ π).map Prod.snd = ν)
    (f : boundedTests T E) :
    (∫ q, ‖f.val q‖^2 ∂ν) =
      (∫ s, spinContractedCovariance (π s) f.val f.val ∂μ) +
        ∫ s, ‖(kernelMap π f).val s‖^2 ∂μ := by
  obtain ⟨hf,B,hB,hb⟩ := f.property
  have hm := (kernelMap π f).property.1
  have hmean : ∀ s, ‖(kernelMap π f).val s‖ ≤ B := fun s =>
    (norm_integral_le_of_norm_le_const (ae_of_all (π s) hb)).trans_eq (by simp)
  have hmi : Integrable (fun s => ‖(kernelMap π f).val s‖^2) μ :=
    (integrable_const (B^2)).mono' (hm.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmean s) _)
  have hi : Integrable (fun z : S × T => ‖f.val z.2‖^2) (μ ⊗ₘ π) :=
    (integrable_const (B^2)).mono' ((hf.norm.pow 2).comp_measurable
      measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb z.2) _)
  have hmeas : AEStronglyMeasurable (fun q => ‖f.val q‖^2) ν :=
    (hf.norm.pow 2).aestronglyMeasurable
  rw [← hν, integral_map measurable_snd.aemeasurable (hν ▸ hmeas)]
  change (∫ z : S × T, ‖f.val z.2‖^2 ∂μ ⊗ₘ π) = _
  rw [Measure.integral_compProd hi]
  have he (s : S) := fibre_variance (π s)
    (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb) :
      MemLp f.val 2 (π s))
  have hci : Integrable (fun s => spinContractedCovariance (π s) f.val f.val) μ := by
    have ht := hi.integral_compProd
    apply (ht.sub hmi).congr
    filter_upwards [] with s
    change (∫ q, ‖f.val q‖^2 ∂π s) - ‖∫ q, f.val q ∂π s‖^2 = _
    linarith [he s]
  rw [← integral_add hci hmi]
  exact integral_congr_ae (ae_of_all _ he)

/-- Squared L² moments are stable under an L² perturbation. -/
theorem square_moment_difference {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {A B D : ℝ} (hA : (eLpNorm f 2 μ).toReal ≤ A)
    (hB : (eLpNorm g 2 μ).toReal ≤ B)
    (hD : (eLpNorm (f-g) 2 μ).toReal ≤ D) :
    |(∫ q, ‖f q‖^2 ∂μ) - ∫ q, ‖g q‖^2 ∂μ| ≤ (A+B)*D := by
  have he (q : Ω) : ‖f q‖^2 - ‖g q‖^2 = inner ℝ (f q+g q) (f q-g q) := by
    simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm (g q) (f q)]
    ring
  have hff := (integral_inner_bound hf hf).1
  have hgg := (integral_inner_bound hg hg).1
  simp only [real_inner_self_eq_norm_sq] at hff hgg
  rw [← integral_sub hff hgg]
  simp_rw [he]
  have hh := (integral_inner_bound (hf.add hg) (hf.sub hg)).2
  have hsum : (eLpNorm (f+g) 2 μ).toReal ≤ A+B := by
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (by norm_num : 1 ≤ (2:ℝ≥0∞)) (f := f) (g := g) (μ := μ))
    rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at ht
    exact ht.trans (add_le_add hA hB)
  exact hh.trans (mul_le_mul hsum hD ENNReal.toReal_nonneg
    (add_nonneg (ENNReal.toReal_nonneg.trans hA) (ENNReal.toReal_nonneg.trans hB)))

end SigmaModel.SpinAccumulation
