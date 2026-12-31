module

public import SigmaModel.Proofs.Range.BondDerivatives.LinearEstimates

/-! Finite weighted moment sums and integrated Hilbert pairings, P2:L6381–6419. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

/-- The triangle inequality for a finite weighted sum with a common moment budget. -/
theorem eLpNorm_weighted_finset_le {Ω I E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (S : Finset I) (w : I → ℝ) (v : I → Ω → E) {M : ℝ}
    (hv : ∀ i ∈ S, eLpNorm (v i) p μ ≤ ENNReal.ofReal M) :
    eLpNorm (fun q => ∑ i ∈ S, w i • v i q) p μ ≤
      ENNReal.ofReal ((∑ i ∈ S, |w i|) * M) := by
  have he : (fun q => ∑ i ∈ S, w i • v i q) = ∑ i ∈ S, w i • v i := by
    funext q
    simp
  rw [he]
  refine (eLpNorm_sum_le hp).trans ?_
  simp_rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i ∈ S, ENNReal.ofReal |w i| * ENNReal.ofReal M :=
      Finset.sum_le_sum fun i hi => mul_le_mul' le_rfl (hv i hi)
    _ = _ := by
      rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), Finset.sum_mul]

/-- An integrated real Hilbert pairing is bounded by the product of its fourth moments. -/
theorem integral_inner_four_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → E} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hf' : eLpNorm f 4 μ ≤ ENNReal.ofReal A) (hg' : eLpNorm g 4 μ ≤ ENNReal.ofReal B) :
    |∫ q, ⟪f q, g q⟫_ℝ ∂μ| ≤ A * B := by
  let inst : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num : 0 ≤ (4:ℝ)⁻¹) (by norm_num)]
    norm_num⟩
  have hb := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (inner ℝ) 1 continuous_inner hf.aestronglyMeasurable hg.aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa only [NNReal.coe_one, one_mul, Real.norm_eq_abs] using
        abs_real_inner_le_norm (f z) (g z))
  simp only [ENNReal.coe_one, one_mul] at hb
  let h := fun q => ⟪f q, g q⟫_ℝ
  have hm : AEStronglyMeasurable h μ := continuous_inner.comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have h1 : eLpNorm h 1 μ ≤ ENNReal.ofReal (A * B) := by
    rw [ENNReal.ofReal_mul hA]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (hb.trans (mul_le_mul' hf' hg'))
  calc
    |∫ q, ⟪f q, g q⟫_ℝ ∂μ| = ‖∫ q, h q ∂μ‖ := rfl
    _ ≤ ∫ q, ‖h q‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm h 1 μ).toReal := by
      rw [integral_norm_eq_lintegral_enorm hm,
        eLpNorm_one_eq_lintegral_enorm hm]
    _ ≤ A * B := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA hB) h1

end SigmaModel
