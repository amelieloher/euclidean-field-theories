module

public import KPZ.Proofs.Foundations.Noise.Limit
public import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
public import KPZ.Proofs.Foundations.Noise.OrthogonalExpansion
import KPZ.Proofs.Foundations.Noise.PartialSumMartingale
import Mathlib.Probability.Martingale.Convergence

/-! # Pointwise convergence of white-noise expansions

The partial sums form a scalar martingale. Their vector expansion gives an
`L²` limit via the white-noise isometry and identifies the almost sure limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.Noise

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {e : ℕ → NoiseSpace l}
  {h k : NoiseSpace l}

theorem ae_tendsto_seriesPartial_of_hasSum (hξ : IsWhiteNoise l ξ P)
    (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0)
    (hs : HasSum (fun i => ⟪e i, h⟫_ℝ • e i) k) :
    ∀ᵐ ω ∂P, Tendsto (fun n => seriesPartial e (ξ ∘ e) n h ω) atTop (𝓝 (ξ k ω)) := by
  let c (i : ℕ) := ⟪e i, h⟫_ℝ
  let X (i : ℕ) (ω : Ω) := c i * ξ (e i) ω
  let S (n : ℕ) := ∑ i ∈ Finset.range (n + 1), X i
  have hm (i : ℕ) : StronglyMeasurable (X i) :=
    (measurable_const.mul (measurable_eval hξ (e i))).stronglyMeasurable
  have hind : iIndepFun X P :=
    (iIndepFun_whiteNoiseCoordinates hξ e he).comp (fun i x => c i * x)
      (fun i => measurable_const.mul measurable_id)
  have hi (i : ℕ) : Integrable (X i) P :=
    ((memLp_eval hξ (e i)).integrable one_le_two).const_mul _
  have h0 (i : ℕ) : ∫ ω, X i ω ∂P = 0 := by
    simp only [X, integral_const_mul, hξ.integral_eq_zero, mul_zero]
  have hmart := (martingale_sum_range_succ hm hind hi h0).submartingale
  let U := whiteNoiseToL2 hξ
  let T (n : ℕ) := ∑ i ∈ Finset.range (n + 1), c i • U (e i)
  have hT : Tendsto T atTop (𝓝 (U k)) := by
    simpa only [T, c, LinearIsometry.coe_toContinuousLinearMap, map_smul] using
      (tendsto_add_atTop_iff_nat 1).2 (hs.mapL U.toContinuousLinearMap).tendsto_sum_nat
  have hST (n : ℕ) : ⇑(T n) =ᵐ[P] S n := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    exact eventuallyEq_sum fun i _ =>
      (Lp.coeFn_smul (c i) (U (e i))).trans
        ((whiteNoiseToL2_ae_eval hξ (e i)).const_smul (c i))
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto T hT).exists_norm_le
  have hb (n : ℕ) : eLpNorm (S n) 1 P ≤ ENNReal.ofReal C := by
    rw [eLpNorm_congr_ae (hST n).symm]
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ ⟨n, rfl⟩)
  have ha := hmart.exists_ae_tendsto_of_bdd hb
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  filter_upwards [ha, hsub, ae_all_iff.2 hST, whiteNoiseToL2_ae_eval hξ k]
    with ω hω hω' hseq hUk
  obtain ⟨y, hy⟩ := hω
  have hy' : Tendsto (fun n => S (ns n) ω) atTop (𝓝 (ξ k ω)) := by
    change U k ω = ξ k ω at hUk
    simpa only [hseq, hUk] using hω'
  have hey := tendsto_nhds_unique (hy.comp hns.tendsto_atTop) hy'
  rw [← hey]
  apply (tendsto_add_atTop_iff_nat 1).1
  simpa only [seriesPartial, S, X, c, Function.comp_apply, Finset.sum_apply] using hy

/-- On the closed span, the series limit is a version of the original evaluation
whenever the vector expansion sums to the test function. -/
theorem seriesVersion_ae_eq_of_hasSum (hξ : IsWhiteNoise l ξ P)
    (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0)
    (hs : HasSum (fun i => ⟪e i, h⟫_ℝ • e i) h) :
    seriesVersion e (ξ ∘ e) h =ᵐ[P] ξ h :=
  (ae_tendsto_seriesPartial_of_hasSum hξ he hs).mono fun _ hω => seriesVersion_eq hω

end KPZ.Foundations.Noise
