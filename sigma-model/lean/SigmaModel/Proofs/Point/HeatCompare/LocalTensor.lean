module

public import SigmaModel.Proofs.Field.Dual.Global
public import SigmaModel.Defs.Point.Prediction
public import SigmaModel.Statements.Point.Heat

/-! Local prediction and L² tensor components for PointHeatComparisons, L7690–L7709. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.PointHeatCompare

noncomputable section

variable {I : Type} [Fintype I]

@[expose] def complexTensor (x : EuclideanSpace ℝ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i => (x i : ℂ)

omit [Fintype I] in
theorem complexTensor_measurable : Measurable (complexTensor (I := I)) := by
  unfold complexTensor
  fun_prop

theorem complexTensor_norm (x : EuclideanSpace ℝ I) : ‖complexTensor x‖ = ‖x‖ := by
  have h : ‖complexTensor x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, complexTensor]
  nlinarith [norm_nonneg (complexTensor x), norm_nonneg x]

variable {n R : ℕ} [NeZero R] {μ : Measure (Config (Site R R) n)} [IsProbabilityMeasure μ]

omit [NeZero R] [IsProbabilityMeasure μ] in
private theorem component_memLp {V : Config (Site R R) n → EuclideanSpace ℂ I}
    (hV : Measurable V) (hVL : MemLp V 2 μ) (i : I) : MemLp (fun q => V q i) 2 μ :=
  hVL.of_le ((PiLp.continuous_apply 2 _ i).measurable.comp hV).aestronglyMeasurable
    (ae_of_all _ fun q => PiLp.norm_apply_le (V q) i)

omit [NeZero R] in
/-- Two conditional dual bounds transfer to the spectral norm of their difference. -/
theorem filtered_difference (hn : 0 < n) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hμ : Bg.IsGibbsLaw β μ) (Q : Finset (Site R R))
    (V W : Config (Site R R) n → EuclideanSpace ℂ I)
    (hV : Measurable V) (hW : Measurable W) (hVL : MemLp V 2 μ) (hWL : MemLp W 2 μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hVa : eLpNorm (pointDual β r Q V) 2 μ ≤ ENNReal.ofReal a)
    (hWb : eLpNorm W 2 μ ≤ ENNReal.ofReal b)
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ)
    (hP : Bg.Spectrum.IsFormCalculus (gradGraph μ) P) (f : I → FunL2 μ)
    (hf : ∀ i, (f i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => V q i - W q i) :
    ∑ i, ‖P (fun u => ((1 + pointTime β r * (u : ℝ)).sqrt⁻¹ : ℝ)) (f i)‖ ^ 2 ≤
      2 * a ^ 2 + 2 * b ^ 2 := by
  let T := P (fun u => ((1 + pointTime β r * (u : ℝ)).sqrt⁻¹ : ℝ))
  let v i := (component_memLp hV hVL i).toLp _
  let w i := (component_memLp hW hWL i).toLp _
  have hv (i : I) : (v i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => V q i :=
    (component_memLp hV hVL i).coeFn_toLp
  have hw (i : I) : (w i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => W q i :=
    (component_memLp hW hWL i).coeFn_toLp
  have h1 := (PointGlobal.proof n R R hn I β r hβ hr μ hμ Q V hV hVL).2.2 P hP v hv
  have h2 := (PointGlobal.proof n R R hn I β r hβ hr μ hμ Q W hW hWL)
  have h2' := (h2.2.2 P hP w hw).trans (h2.2.1.trans hWb)
  have h1' := (ENNReal.ofReal_le_ofReal_iff ha).mp (h1.trans hVa)
  have h2'' := (ENNReal.ofReal_le_ofReal_iff hb).mp h2'
  have hvsum : (∑ i, ‖T (v i)‖ ^ 2) ≤ a ^ 2 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖T (v i)‖)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1' 2
  have hwsum : (∑ i, ‖T (w i)‖ ^ 2) ≤ b ^ 2 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖T (w i)‖)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2'' 2
  have he (i : I) : f i = v i - w i := by
    apply Lp.ext
    filter_upwards [hf i, hv i, hw i, Lp.coeFn_sub (v i) (w i)] with q hfq hvq hwq heq
    simp only [Pi.sub_apply] at heq
    rw [heq, hvq, hwq, hfq]
  change ∑ i, ‖T (f i)‖ ^ 2 ≤ _
  simp_rw [he, map_sub]
  calc
    _ ≤ ∑ i, (2 * ‖T (v i)‖ ^ 2 + 2 * ‖T (w i)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (T (v i)) (T (w i))) 2
      nlinarith [sq_nonneg (‖T (v i)‖ - ‖T (w i)‖)]
    _ = 2 * (∑ i, ‖T (v i)‖ ^ 2) + 2 * (∑ i, ‖T (w i)‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

end

end SigmaModel.PointHeatCompare
