module

public import Phi44.Proofs.P1.Couple.GaussianSpan
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The covariance-matched Gaussian coordinates as real Hilbert-space
vectors for the isometry at paper line 3356. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

private theorem measurable_pairing (v : Site →₀ ℝ) : Measurable (finsuppPairing v) := by
  unfold finsuppPairing Finsupp.sum
  exact Finset.measurable_sum _ fun x _ => measurable_const.mul (measurable_pi_apply x)

private theorem pair_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {v : ℝ≥0} (h : μ.map f = gaussianReal 0 v)
    (u : Lp ℝ 2 μ) (hu : f =ᵐ[μ] u) : ‖u‖ ^ 2 = v := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ ω, (f ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu] with ω hω
      rw [hω, Real.inner_apply, pow_two]
    _ = ∫ x, x ^ 2 ∂gaussianReal 0 v := by
      rw [← h, integral_map hf.aemeasurable (by fun_prop)]
    _ = _ := by
      have hh := variance_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral measurable_id.aemeasurable] at hh
      simpa only [id_eq, integral_id_gaussianReal, sub_zero] using hh

/-- The measured realization of a centered Gaussian field supplies (L^2)
coordinates. Their finite sums have the Gaussian quadratic variances,
and every vector in their real span has the corresponding Gaussian law. -/
public theorem coupling_gaussian_L2_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → Field) (hY : Measurable Y) (K : Site → Site → ℝ)
    (hG : IsCenteredGaussianField (μ.map Y) K) :
    ∃ a : Site → Lp ℝ 2 μ, (∀ x, (fun ω => Y ω x) =ᵐ[μ] a x) ∧
      (∀ v : Site →₀ ℝ, ‖v.sum (fun x c => c • a x)‖ ^ 2 = gaussianQuadratic K v) ∧
      ∀ u ∈ Submodule.span ℝ (Set.range a), μ.map u = gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2)) := by
  have hpair (v : Site →₀ ℝ) :
      μ.map (finsuppPairing v ∘ Y) = gaussianReal 0 (Real.toNNReal (gaussianQuadratic K v)) := by
    rw [← Measure.map_map (measurable_pairing v) hY]
    exact (hG.2.2 v).2
  have hcoord (x : Site) : MemLp (fun ω => Y ω x) 2 μ := by
    have hh := hpair (Finsupp.single x 1)
    have hsingle : finsuppPairing (Finsupp.single x 1) ∘ Y = fun ω => Y ω x := by
      funext ω
      simp only [Function.comp_apply, finsuppPairing, Finsupp.sum_single_index, zero_mul, one_mul]
    rw [hsingle] at hh
    have hmeas : Measurable (fun ω => Y ω x) := (measurable_pi_apply x).comp hY
    have hm : MemLp (id : ℝ → ℝ) 2 (μ.map (fun ω => Y ω x)) := by
      rw [hh]
      exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).mp hm
  let a (x : Site) := (hcoord x).toLp _
  have ha (x : Site) : (fun ω => Y ω x) =ᵐ[μ] a x := (hcoord x).coeFn_toLp.symm
  have hsum (v : Site →₀ ℝ) : (finsuppPairing v ∘ Y) =ᵐ[μ] ⇑(v.sum (fun x c => c • a x) : Lp ℝ 2 μ) := by
    change (fun ω => ∑ x ∈ v.support, v x * Y ω x) =ᵐ[μ] (⇑(∑ x ∈ v.support, v x • a x))
    have hall : ∀ᵐ ω ∂μ, ∀ x, Y ω x = a x ω := ae_all_iff.mpr ha
    have hsmul : ∀ᵐ ω ∂μ, ∀ x, (v x • a x : Lp ℝ 2 μ) ω = v x * a x ω :=
      ae_all_iff.mpr fun x => Lp.coeFn_smul (v x) (a x)
    filter_upwards [hall, hsmul, Lp.coeFn_finsetSum v.support (fun x => v x • a x)]
      with ω hallω hsmulω hsumω
    rw [hsumω, Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [hallω, hsmulω]
  have hvar (v : Site →₀ ℝ) : ‖v.sum (fun x c => c • a x)‖ ^ 2 = gaussianQuadratic K v := by
    simpa only [Real.coe_toNNReal _ (hG.2.2 v).1] using
      pair_norm_sq ((measurable_pairing v).comp hY) (hpair v) _ (hsum v)
  refine ⟨a, ha, hvar, ?_⟩
  intro u hu
  rw [← Finsupp.range_linearCombination] at hu
  obtain ⟨v, rfl⟩ := hu
  rw [Finsupp.linearCombination_apply, hvar, ← Measure.map_congr (hsum v)]
  exact hpair v

end Phi44.Proofs
