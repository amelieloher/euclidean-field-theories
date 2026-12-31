module

public import SigmaModel.Statements.Entropy.Assembly
public import SigmaModel.Proofs.Entropy.Product.ConditionalProduct
public import SigmaModel.Proofs.Entropy.KL.ReferenceChange
public import SigmaModel.Proofs.Entropy.KL.Pinsker
public import SigmaModel.Proofs.Cal.ReverseMGF.Variation

/-! Bounded marginal tests in conditional Pinsker for TiltRectangleMoments, P2:L5346–5351. -/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

theorem abs_integral_sub_le_mul_tv {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (hf : Measurable f) {B : ℝ} (hB : 0 < B) (hb : ∀ x, |f x| ≤ B) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * B * (Bg.tv μ ν).toReal := by
  have h := CalReverseMGF.abs_integral_sub_le_tv μ ν (fun x => f x / B) (hf.div_const B)
    (fun x => by rw [abs_div, abs_of_pos hB]; exact (div_le_one hB).mpr (hb x))
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hB, div_le_iff₀ hB] at h
  exact h.trans_eq (by ring)

/-- The product entropy budget controls the squares of the joint exterior-and-marginal TV
distances. In particular it controls each bounded marginal test averaged over the exterior. -/
theorem product_tests {W I : Type*} [MeasurableSpace W] [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η ρ : Kernel W (∀ i, X i)) [IsMarkovKernel κ] [IsMarkovKernel η] [IsMarkovKernel ρ]
    (π : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (π i)]
    (hπ : ∀ w, ρ w = Measure.pi (fun i => π i w))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hKL : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ .ofReal b)
    (hdom : ∀ w, η w ≤ ENNReal.ofReal (Real.exp a) • ρ w) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ 2 * ∑ i, d i ^ 2 ≤ a + b ∧
      ∀ i (f : X i → ℝ), Measurable f → ∀ (B : ℝ), 0 < B → (∀ x, |f x| ≤ B) →
        |(∫ z, f z.2 ∂μ ⊗ₘ κ.map (fun x => x i)) - ∫ z, f z.2 ∂μ ⊗ₘ π i| ≤
          2 * B * d i := by
  have hdom' : ν ⊗ₘ η ≤ ENNReal.ofReal (Real.exp a) • (ν ⊗ₘ ρ) := by
    refine Measure.le_iff.mpr fun S hS => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.compProd_apply hS,
      Measure.compProd_apply hS]
    have hmeas : Measurable (fun w => ρ w (Prod.mk w ⁻¹' S)) :=
      by
        have hm := ((measurable_const : Measurable fun _ : W × (∀ i, X i) =>
          (1 : ℝ≥0∞)).indicator hS).lintegral_kernel_prod_right' (κ := ρ)
        convert hm using 1
        funext w
        rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
        congr 1
    rw [← lintegral_const_mul _ hmeas]
    exact lintegral_mono fun w => hdom w _
  have hsum := entropyRectangleSum_of_product EntropyConditionalProduct.proof
    EntropyReferenceChange.proof W I X μ ν κ η ρ π hπ a ha hdom'
  let P (i : I) := μ ⊗ₘ κ.map (fun x => x i)
  let Q (i : I) := μ ⊗ₘ π i
  have hK (i : I) : IsMarkovKernel (κ.map (fun x => x i)) :=
    Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
  have hP (i : I) : IsProbabilityMeasure (P i) := by dsimp [P]; infer_instance
  have hQ (i : I) : IsProbabilityMeasure (Q i) := by dsimp [Q]; infer_instance
  let d (i : I) := (Bg.tv (P i) (Q i)).toReal
  refine ⟨d, fun _ => ENNReal.toReal_nonneg, ?_, fun i f hf B hB hfb => ?_⟩
  · have hsum' : (∑ i, klDiv (P i) (Q i)) ≤ ENNReal.ofReal (a + b) := by
      rw [add_comm a b, ENNReal.ofReal_add hb ha]
      exact hsum.trans (add_le_add_left hKL _)
    have hpins (i : I) := EntropyPinsker.proof _ (P i) (Q i)
    have htot : 2 * (∑ i, Bg.tv (P i) (Q i) ^ 2) ≤ ENNReal.ofReal (a + b) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun i _ => hpins i).trans hsum'
    have htop (i : I) : Bg.tv (P i) (Q i) ^ 2 ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (a + b)) ENNReal.ofReal_ne_top ?_
      refine (Finset.single_le_sum (f := fun j => Bg.tv (P j) (Q j) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans (le_trans ?_ htot)
      simpa using (le_mul_of_one_le_left (zero_le : 0 ≤ ∑ i, Bg.tv (P i) (Q i) ^ 2)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have ht := ENNReal.toReal_le_of_le_ofReal (add_nonneg ha hb) htot
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => htop i)] at ht
    simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_pow, d] using ht
  · exact abs_integral_sub_le_mul_tv (P i) (Q i) (fun z => f z.2) (hf.comp measurable_snd)
      hB (fun z => hfb z.2)

/-- Cauchy–Schwarz applied to the sum of the marginal variation distances. -/
theorem mean_le_sqrt_of_sum_sq {I : Type*} [Fintype I] (d : I → ℝ)
    {e : ℝ} (he : 2 * ∑ i, d i ^ 2 ≤ (Fintype.card I : ℝ) * e)
    (hI : 0 < Fintype.card I) :
    (∑ i, d i) / Fintype.card I ≤ Real.sqrt (e / 2) := by
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hI
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hcard)]
  calc
    _ ≤ (∑ i, d i ^ 2) * Fintype.card I := hcs
    _ ≤ ((Fintype.card I : ℝ) * e / 2) * Fintype.card I :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by norm_num)).mpr (by linarith)) hcard.le
    _ = _ := by ring

end SigmaModel.TiltRectangleMoments
