module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Squared label-weighted norms on countable products, for L7490–L7491. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.HeatPlane

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {n : ℕ} {μ : Measure (Config ι n)} [SFinite μ]

/-- A squared weighted norm is a sum of nonnegative site energies. -/
theorem weighted_sq_sum (w : ι → ℝ) (d : FormL2 μ) :
    rangeWeightedNorm w d ^ 2 =
      ∑' x : ι, ∫⁻ q, ENNReal.ofReal (‖w x • d (q, x)‖ ^ 2) ∂μ := by
  let F (z : Config ι n × ι) := w z.2 • d z
  have hF : Measurable F := ((measurable_of_countable w).comp measurable_snd).smul
    (Lp.stronglyMeasurable d).measurable
  rw [rangeWeightedNorm, CostAdjoint.eLpNorm_two_sq hF.aestronglyMeasurable,
    lintegral_prod_symm _ (hF.norm.pow_const 2).ennreal_ofReal.aemeasurable,
    lintegral_count]

/-- A supported field has its weighted energy on the finite set of labels. -/
theorem weighted_sq_region (I : Finset ι) (w : ι → ℝ) (d : FormL2 μ)
    (hd : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ I → d z = 0) :
    rangeWeightedNorm w d ^ 2 =
      ∫⁻ q, ∑ x : I, ENNReal.ofReal (‖w x • d (q, x)‖ ^ 2) ∂μ := by
  classical
  rw [weighted_sq_sum]
  let E (x : ι) := ∫⁻ q, ENNReal.ofReal (‖w x • d (q, x)‖ ^ 2) ∂μ
  have hzero : Function.support E ⊆ (I : Set ι) := by
    intro x hx
    by_contra hn
    apply hx
    have h := Measure.ae_ae_of_ae_prod hd
    have h' : ∀ᵐ q ∂μ, d (q, x) = 0 :=
      h.mono fun q hq => Measure.ae_count_iff.mp hq x hn
    unfold E
    calc
      _ = ∫⁻ _ : Config ι n, (0 : ℝ≥0∞) ∂μ :=
        lintegral_congr_ae (h'.mono fun q hq => by simp [hq])
      _ = 0 := lintegral_zero
  change ∑' x, E x = _
  rw [← tsum_subtype_eq_of_support_subset hzero, tsum_fintype,
    lintegral_finsetSum]
  · rfl
  · intro x _
    exact (((Lp.stronglyMeasurable d).measurable.comp
      (measurable_id.prodMk measurable_const)).const_smul (w x)).norm.pow_const 2
      |>.ennreal_ofReal

omit [SFinite μ] in
/-- Weighted square norms are lower semicontinuous for unweighted L² convergence,
even when the label weight is unbounded. -/
theorem weighted_sq_le_of_tendsto (w : ι → ℝ) (d : FormL2 μ)
    (D : ℕ → FormL2 μ) (hD : Tendsto D atTop (𝓝 d)) (B : ℝ≥0∞)
    (hB : ∀ k, rangeWeightedNorm w (D k) ^ 2 ≤ B) :
    rangeWeightedNorm w d ^ 2 ≤ B := by
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hD).exists_seq_tendsto_ae
  have hm (v : FormL2 μ) :
      AEStronglyMeasurable (fun z : Config ι n × ι => w z.2 • v z)
        (μ.prod Measure.count) :=
    ((measurable_of_countable w).comp measurable_snd).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable v)
  have hb (k : ℕ) : rangeWeightedNorm w (D (s k)) ≤ B ^ (1 / 2 : ℝ) := by
    have hh := ENNReal.rpow_le_rpow (hB (s k)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hh
    norm_num at hh
    exact hh
  have h := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb)
    (fun k => hm (D (s k))) (hm d)
    (hs.mono fun z hz => hz.const_smul (w z.2))
  change rangeWeightedNorm w d ≤ B ^ (1 / 2 : ℝ) at h
  calc
    _ ≤ (B ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := ENNReal.pow_le_pow_left h
    _ = B := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end SigmaModel.HeatPlane
