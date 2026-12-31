module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurable representatives of continuous L¹-valued families

Countable approximations give a jointly measurable representative. Integrating a
jointly measurable representative agrees with Bochner integration in L¹.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.RandomDistribution

/-- A continuous family of L¹ classes on a separable metric space admits jointly
measurable representatives, with equality almost everywhere at each parameter. -/
public theorem exists_joint {X Ω : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) (F : X → Lp ℝ 1 P) (hF : Continuous F) :
    ∃ G : X × Ω → ℝ, Measurable G ∧ ∀ x, (fun ω => G (x, ω)) =ᵐ[P] F x := by
  classical
  let d := denseSeq X
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have he (n : ℕ) : 0 < e n := by positivity
  have hq (n : ℕ) (x : X) : ∃ k, dist (F (d k)) (F x) < e n := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (denseRange_denseSeq X).inter_nhds_nonempty
      (hF.continuousAt (Metric.ball_mem_nhds (F x) (he n)))
    exact ⟨k, hk⟩
  let q (n : ℕ) (x : X) := Nat.find (hq n x)
  have hqm (n : ℕ) : Measurable (q n) :=
    measurable_find (hq n) fun k =>
      (continuous_const.dist hF).measurable measurableSet_Iio
  let V (n : ℕ) (x : X) := F (d (q n x))
  let v (n : ℕ) (z : X × Ω) := V n z.1 z.2
  have hvm (n : ℕ) : Measurable (v n) := by
    let W (p : ℕ × Ω) := F (d p.1) p.2
    have hw : Measurable W :=
      measurable_from_prod_countable_right fun k => (Lp.stronglyMeasurable (F (d k))).measurable
    exact hw.comp (((hqm n).comp measurable_fst).prodMk measurable_snd)
  let G (z : X × Ω) := v 0 z + ∑' n, (v (n + 1) z - v n z)
  refine ⟨G, (hvm 0).add (Measurable.tsum fun n => (hvm (n + 1)).sub (hvm n)), ?_⟩
  intro x
  have hV (n : ℕ) : dist (V n x) (F x) < e n := Nat.find_spec (hq n x)
  have hgeo : Summable e := summable_geometric_of_norm_lt_one (by norm_num)
  have htend : Tendsto (fun n => V n x) atTop (𝓝 (F x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hV n).le) hgeo.tendsto_atTop_zero
  let D (n : ℕ) := V (n + 1) x - V n x
  have hD (n : ℕ) : ‖D n‖ ≤ e (n + 1) + e n := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ (F x)).trans (add_le_add (hV _).le (hV _).le)
  have hs : Summable (fun n => ‖D n‖) :=
    ((hgeo.comp_injective Nat.succ_injective).add hgeo).of_nonneg_of_le
      (fun _ => norm_nonneg _) hD
  have heq : ∑' n, D n = F x - V 0 x := by
    refine tendsto_nhds_unique hs.of_norm.tendsto_sum_tsum_nat ?_
    have H (n : ℕ) : ∑ i ∈ Finset.range n, D i = V n x - V 0 x :=
      Finset.sum_range_sub (fun n => V n x) n
    simpa only [H] using htend.sub_const (V 0 x)
  have hcoe := Lp.coeFn_tsum (f := D) (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  have hdiff : ∀ᵐ ω ∂P, ∀ n : ℕ, D n ω = v (n + 1) (x, ω) - v n (x, ω) :=
    ae_all_iff.mpr fun n => Lp.coeFn_sub _ _
  rw [heq] at hcoe
  filter_upwards [hcoe, hdiff, Lp.coeFn_sub (F x) (V 0 x)] with ω hc hd hsub
  change V 0 x ω + (∑' n, (v (n + 1) (x, ω) - v n (x, ω))) = F x ω
  rw [← tsum_congr hd, ← hc, hsub, Pi.sub_apply, add_sub_cancel]

/-- Jointly measurable representatives can be integrated parameterwise. -/
public theorem integral_joint {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : X → Lp ℝ 1 P} (hF : Integrable F μ) {G : X × Ω → ℝ} (hG : Measurable G)
    (hrep : ∀ x, (fun ω => G (x, ω)) =ᵐ[P] F x) :
    Integrable G (μ.prod P) ∧ (fun ω => ∫ x, G (x, ω) ∂μ) =ᵐ[P] fun ω => (∫ x, F x ∂μ) ω := by
  have hprod : Integrable G (μ.prod P) := by
    refine (integrable_prod_iff hG.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun x => (memLp_one_iff_integrable.mp (Lp.memLp (F x))).congr
        (hrep x).symm
    · refine hF.norm.congr (ae_of_all _ fun x => ?_)
      change ‖F x‖ = ∫ ω, ‖G (x, ω)‖ ∂P
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae ((hrep x).fun_comp norm).symm
  refine ⟨hprod, ?_⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · exact hprod.integral_prod_right
  · exact memLp_one_iff_integrable.mp (Lp.memLp _)
  intro s _ _
  have hle : P.restrict s ≤ (1 : ℝ≥0∞) • P := by simpa using Measure.restrict_le_self
  let R : Lp ℝ 1 P →L[ℝ] Lp ℝ 1 (P.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ∞) hle
  let J : Lp ℝ 1 P →L[ℝ] ℝ := L1.integralCLM.comp R
  have hJ (f : Lp ℝ 1 P) : J f = ∫ ω in s, f ω ∂P := by
    change L1.integralCLM (R f) = _
    rw [← L1.integral_eq, L1.integral_eq_integral]
    exact integral_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ∞) hle f)
  rw [← hJ, ← J.integral_comp_comm hF]
  rw [integral_integral_swap (μ := P.restrict s) (ν := μ)
    (f := fun ω x => G (x, ω))]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (∫ ω in s, G (x, ω) ∂P) = J (F x)
    rw [hJ]
    exact integral_congr_ae ((hrep x).filter_mono (ae_mono Measure.restrict_le_self))
  · exact hprod.swap.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

end Phi44Eps.Proofs.RandomDistribution
