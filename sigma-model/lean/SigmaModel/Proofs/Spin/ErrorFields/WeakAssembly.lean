module

public import SigmaModel.Proofs.Spin.Prediction.Defect
public import SigmaModel.Statements.Spin.Errors
public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Tools.History.Jensen

/-!
# Changing the comparison function in a weak divergence (L3557–L3570)

The conditional mean of the defect is given in the prediction moment hypothesis.
Subtract the conditional mean of the scalar transfer error and add that defect mean.
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory ProbabilityTheory SpinPredictionBounds
open scoped ENNReal NNReal

/-- The weak identity persists after changing the output-only term in the defect. -/
theorem weak_replace_output {G : Type} [Fintype G] {n : ℕ}
    (μ : Measure (Config G n)) [IsProbabilityMeasure μ]
    (f err : Config G n → ℝ) (A B : ℝ) (u : Config G n → G → Amb n)
    (hf : Integrable f μ)
    (h : SpinWeakDivergence μ u (fun q => f q - A - err q)) :
    SpinWeakDivergence μ u
      (fun q => (f q - B) - (err q - (∫ q, err q ∂μ) + (∫ q, (f q-B) ∂μ))) := by
  have herr : Integrable err μ := by
    have hi := ((hf.sub (integrable_const A)).sub h.2.1)
    exact hi.congr (ae_of_all _ fun q => by simp only [Pi.sub_apply]; ring)
  have he := conditional_difference μ f err A u hf herr h
  have hmean : (∫ q, f q-B ∂μ) = (∫ q, err q ∂μ) + A-B := by
    rw [integral_sub hf (integrable_const B), integral_const, probReal_univ, one_smul]
    rw [integral_sub hf (integrable_const A), integral_const, probReal_univ, one_smul] at he
    linarith
  have heq : (fun q => (f q - B) - (err q - (∫ q, err q ∂μ) +
      (∫ q, (f q-B) ∂μ))) = fun q => f q - A - err q := by
    funext q
    rw [hmean]
    ring
  rwa [heq]

/-- Conditional centering of the transfer error costs at most twice its Lp norm. -/
theorem centered_error_lp {G V : Type} [Fintype G] {n : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    (κ : Kernel V (Config G n)) [IsMarkovKernel κ] (p : ℝ≥0) (hp : 1 ≤ p)
    (err : V × Config G n → ℝ) (d : V → ℝ) (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (herr : SpinLpLe (μ ⊗ₘ κ) p err C)
    (hi : ∀ V, Integrable (fun q => err (V,q)) (κ V))
    (hd : SpinLpLe μ p d A) :
    SpinLpLe (μ ⊗ₘ κ) p
      (fun q => err q - (∫ v, err (q.1,v) ∂κ q.1) + d q.1) (2*C+A) := by
  have hmean := conditional_lp μ κ p hp err herr.1 hi C hC herr
  have hpres : MeasurePreserving (Prod.fst : V × Config G n → V) (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  have hlift {f : V → ℝ} {B : ℝ} (h : SpinLpLe μ p f B) :
      SpinLpLe (μ ⊗ₘ κ) p (fun q => f q.1) B := by
    refine ⟨h.1.comp_measurable measurable_fst, ?_⟩
    change eLpNorm (f ∘ Prod.fst) (p : ℝ≥0∞) _ ≤ _
    rw [eLpNorm_comp_measurePreserving h.1.aestronglyMeasurable hpres]
    exact h.2
  have hneg : SpinLpLe (μ ⊗ₘ κ) p
      (-(fun q : V × Config G n => ∫ v, err (q.1,v) ∂κ q.1)) C := by
    have hm := hlift hmean
    exact ⟨hm.1.neg, by rw [eLpNorm_neg]; exact hm.2⟩
  have h := lp_sub_triangle hp hC hC herr hneg
  have h' := lp_sub_triangle hp (add_nonneg hC hC) hA h (hlift hd)
  convert h' using 1; ring

/-- Collect the scalar residuals for the same field into the tensor residual. -/
theorem tensor_error_assembly {G V : Type} [Fintype G] {n l : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    (κ : Kernel V (Config G n)) [IsMarkovKernel κ] (p : ℝ≥0) (hp : 1 ≤ p)
    (F : Config G n → Tensor n l) (A B : V → Tensor n l)
    (U : V × Config G n → SpinTensorField G n l)
    (err : (Fin l → Fin n) → V × Config G n → ℝ)
    (E D : ℝ) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hf : ∀ V, Integrable F (κ V))
    (herr : ∀ j, SpinLpLe (μ ⊗ₘ κ) p (err j) E)
    (hweak : ∀ V j, SpinWeakDivergence (κ V) (fun q y => U (V,q) y j)
      (fun q => F q j - A V j - err j (V,q)))
    (hdef : SpinLpLe μ p (fun V => ∫ q, F q - B V ∂κ V) D) :
    ∃ e : V × Config G n → Tensor n l,
      SpinLpLe (μ ⊗ₘ κ) p e (Fintype.card (Fin l → Fin n) * (2*E+D)) ∧
      ∀ V j, SpinWeakDivergence (κ V) (fun q y => U (V,q) y j)
        (fun q => (F q - B V) j - e (V,q) j) := by
  let d := fun V => ∫ q, F q - B V ∂κ V
  let e₀ : (Fin l → Fin n) → V × Config G n → ℝ :=
    fun j q => err j q - (∫ v, err j (q.1,v) ∂κ q.1) + d q.1 j
  let e : V × Config G n → Tensor n l := fun q => WithLp.toLp 2 (fun j => e₀ j q)
  have hcoord (V : V) (j : Fin l → Fin n) :
      Integrable (fun q => F q j) (κ V) := (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hf V)
  have hmean (V : V) (j : Fin l → Fin n) : d V j = ∫ q, (F q j - B V j) ∂κ V := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) j
    change L (∫ q, F q - B V ∂κ V) = _
    exact (L.integral_comp_comm (show Integrable (fun q => F q - B V) (κ V) from
      (hf V).sub (integrable_const _))).symm
  have he (j : Fin l → Fin n) :
      SpinLpLe (μ ⊗ₘ κ) p (e₀ j) (2*E+D) := by
    have hi (V : V) : Integrable (fun q => err j (V,q)) (κ V) := by
      have hi := ((hcoord V j).sub (integrable_const (A V j))).sub (hweak V j).2.1
      exact hi.congr (ae_of_all _ fun q => by simp only [Pi.sub_apply]; ring)
    have hdj : SpinLpLe μ p (fun V => d V j) D := by
      have hm := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_stronglyMeasurable hdef.1
      exact ⟨hm, (eLpNorm_mono_real hm.aestronglyMeasurable
        (fun V => PiLp.norm_apply_le (d V) j)).trans (SpinGrouped.lp_norm hdef).2⟩
    exact centered_error_lp μ κ p hp (err j) (fun V => d V j) E D hE hD (herr j) hi hdj
  refine ⟨e, tensor_lp_coordinates _ p hp e ?_ _ (by positivity) he, ?_⟩
  · apply Measurable.stronglyMeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin l → Fin n => ℝ)).measurable.comp
      (Measurable.of_eval fun j => (he j).1.measurable)
  · intro V j
    have h := weak_replace_output (κ V) (fun q => F q j) (fun q => err j (V,q))
      (A V j) (B V j) (fun q y => U (V,q) y j) (hcoord V j) (hweak V j)
    rw [← hmean V j] at h
    exact h

end SigmaModel.SpinErrorFieldsBounds

