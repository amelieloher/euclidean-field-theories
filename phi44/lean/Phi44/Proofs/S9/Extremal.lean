module

public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Extremal.Symmetry
import Phi44.Proofs.S9.Extremal.Equality
import Phi44.Proofs.S9.Extremal.BoxPressure
import Phi44.Proofs.S9.Extremal.LowerSlope
import Phi44.Proofs.Foundations.GPPS.Limit.Plus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Lemma 9.2, extremal tempered Gibbs measures, phi44.tex lines 2755–2794. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

open Extremal GPPS GPPSLimit

private theorem upperSlopeBound (hm : GibbsMoments.Stmt) (hp : PressureLimit.Stmt)
    (hfkg : FKGContinuous.Stmt) (hG : GriffithsGinibre.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) {m : ℝ} {μ : Measure Field} (hμ : IsLargestTemperedGibbs g m μ)
    {h : ℝ} (hh : 0 < h) :
    (∫ φ, φ 0 ∂μ) ≤ (pressure g m h - pressure g m 0) / h := by
  obtain ⟨e, he, hs⟩ := uniform_mean_sandwich hm hd hfkg hg hμ.1
  obtain ⟨δ, hδ, hPress⟩ := plus_box_pressure_upper hm hg m h
  let M := ∫ φ, φ 0 ∂μ
  have ht (t : ℝ) := ((hp g hg m t).2.2.2.comp (tendsto_add_atTop_nat 1))
  have hlim : Tendsto (fun r : ℕ =>
      ((zeroBoxPressure g m h (r + 1) - zeroBoxPressure g m 0 (r + 1)) + δ r) / h +
        e (r + 1)) atTop (𝓝 ((pressure g m h - pressure g m 0) / h)) := by
    simpa only [Function.comp_apply, add_zero] using
      ((((ht h).sub (ht 0)).add hδ).div_const h).add (he.comp (tendsto_add_atTop_nat 1))
  apply ge_of_tendsto hlim
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hs] with r hr
  let U := box (r + 1)
  let V := (U.card : ℝ)
  let ν := specification g m 0 U (plusBoundary (r + 1))
  have hinv := largest_invariant hμ
  have hsum : ∑ _x ∈ U, (M - e (r + 1)) ≤ ∑ x ∈ U, ∫ φ, φ x ∂ν := by
    refine Finset.sum_le_sum fun x hx => sub_le_iff_le_add.mpr ?_
    have H := hr x hx
    rw [invariant_coordinate_mean hinv x] at H
    exact H
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hV : 0 < V := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨0, by
      simp only [U, box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
      exact fun _ => ⟨by omega, Int.natCast_nonneg _⟩⟩
  have hAvg : M - e (r + 1) ≤ (∑ x ∈ U, ∫ φ, φ x ∂ν) / V := by
    apply (le_div_iff₀ hV).mpr
    rwa [mul_comm]
  have hSec := plus_box_support hd hg m h (r + 1)
  have hlo := zero_box_pressure_le_plus hG hd hg m (r + 1)
  have hup := hPress r
  have hB : h * (M - e (r + 1)) ≤
      zeroBoxPressure g m h (r + 1) - zeroBoxPressure g m 0 (r + 1) + δ r :=
    (mul_le_mul_of_nonneg_left hAvg hh.le).trans (hSec.trans (by linarith only [hlo, hup]))
  have hM := (le_div_iff₀ hh).mpr (by simpa only [mul_comm] using hB)
  linarith only [hM]

private theorem plusSlope (hm : GibbsMoments.Stmt) (hp : PressureLimit.Stmt)
    (hfkg : FKGContinuous.Stmt) (hG : GriffithsGinibre.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) {m : ℝ} {μ : Measure Field} (hμ : IsLargestTemperedGibbs g m μ) :
    IsTranslationInvariant μ ∧ Integrable (fun φ => φ 0) μ ∧
      HasDerivWithinAt (pressure g m) (∫ φ, φ 0 ∂μ) (Ici 0) 0 := by
  let : IsProbabilityMeasure μ := hμ.1.1.1
  obtain ⟨_, _, hC⟩ := tempered_square_bound hm hg m
  have hi := coordinate_integrable 0 (hC hμ.1 0).1
  have hcv := limit_pressure_convex hd hp hg m
  have h0 : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  have ha := hcv.hasDerivWithinAt_rightDeriv_of_mem_interior h0
  have hl := lower_slope_bound hm hp hd hg hμ hi ha
  have hu := ge_of_tendsto (reciprocal_secant_limit ha) (Eventually.of_forall fun n =>
    upperSlopeBound hm hp hfkg hG hd hg hμ (h := ((n : ℝ) + 1)⁻¹) (by positivity))
  have he := le_antisymm hl hu
  exact ⟨largest_invariant hμ, hi, he ▸ ha.Ici_of_Ioi⟩

private theorem minusSlope (hm : GibbsMoments.Stmt) (hp : PressureLimit.Stmt)
    (hfkg : FKGContinuous.Stmt) (hG : GriffithsGinibre.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) {m : ℝ} {μ : Measure Field} (hμ : IsSmallestTemperedGibbs g m μ) :
    IsTranslationInvariant μ ∧ Integrable (fun φ => φ 0) μ ∧
      HasDerivWithinAt (pressure g m) (∫ φ, φ 0 ∂μ) (Iic 0) 0 := by
  let : IsProbabilityMeasure μ := hμ.1.1.1
  obtain ⟨_, _, hC⟩ := tempered_square_bound hm hg m
  have hi := coordinate_integrable 0 (hC hμ.1 0).1
  refine ⟨smallest_invariant hμ, hi, ?_⟩
  have hd' := (plusSlope hm hp hfkg hG hd hg (smallest_flip hμ)).2.2
  have hn : Measurable (fun φ : Field => -φ) := by fun_prop
  rw [integral_map hn.aemeasurable (measurable_pi_apply (0 : Site)).aestronglyMeasurable] at hd'
  simp only [Pi.neg_apply, integral_neg] at hd'
  have hc := hd'.comp_of_eq 0 (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
    (show MapsTo (fun t : ℝ => -t) (Iic 0) (Ici 0) from fun t ht => neg_nonneg.mpr ht)
    (neg_zero.symm : (0 : ℝ) = -0)
  rw [show pressure g m ∘ (fun t : ℝ => -t) = pressure g m from
    funext (limit_pressure_even hp hg m)] at hc
  simpa only [mul_neg_one, neg_neg] using hc

/-- Lemma 9.2 from the moment and finite-volume correlation estimates. -/
public theorem extremalMeasures_of (h1 : Phi44.GibbsMoments.Stmt) (h2 : Phi44.PressureLimit.Stmt)
    (h3 : Phi44.FKGContinuous.Stmt) (h4 : Phi44.GriffithsGinibre.Stmt)
    (h5 : Phi44.DataGibbsIsProbability.Stmt) : Phi44.ExtremalMeasures.Stmt := by
  intro g hg m
  have hlarge := exists_largest h5 h1 h3 hg m
  obtain ⟨γ, hγ, huniq⟩ := hlarge
  let γminus := γ.map (fun φ => -φ)
  have hs : IsSmallestTemperedGibbs g m γminus := largest_flip hγ
  let : IsProbabilityMeasure γ := hγ.1.1.1
  let : IsProbabilityMeasure γminus := hs.1.1.1
  have hsmall : ∃! ρ : Measure Field, IsSmallestTemperedGibbs g m ρ := by
    refine ⟨γminus, hs, fun ρ hρ => ?_⟩
    let : IsProbabilityMeasure ρ := hρ.1.1.1
    exact stochastic_order_antisymm (hρ.2 γminus hs.1) (hs.2 ρ hρ.1)
  refine ⟨fun h => (h2 g hg m h).2.2.1, ⟨γ, hγ, huniq⟩, hsmall,
    fun _ h => plusSlope h1 h2 h3 h4 h5 hg h,
    fun _ h => minusSlope h1 h2 h3 h4 h5 hg h, fun hz => ?_⟩
  have hplus := plusSlope h1 h2 h3 h4 h5 hg hγ
  have hzero : (∫ φ, φ 0 ∂γ) = 0 :=
    (hplus.2.2.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hz.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hzero' : (∫ φ, φ 0 ∂γminus) = 0 := by
    have hn : Measurable (fun φ : Field => -φ) := by fun_prop
    unfold γminus
    rw [integral_map hn.aemeasurable (measurable_pi_apply (0 : Site)).aestronglyMeasurable]
    simp only [Pi.neg_apply, integral_neg, hzero, neg_zero]
  obtain ⟨_, _, hC⟩ := tempered_square_bound h1 hg m
  have heq : γminus = γ := eq_of_order_and_means (hs.2 γ hγ.1)
    (fun x => coordinate_integrable x (hC hs.1 x).1)
    (fun x => coordinate_integrable x (hC hγ.1 x).1) (fun x => by
      rw [invariant_coordinate_mean (smallest_invariant hs) x,
        invariant_coordinate_mean hplus.1 x, hzero, hzero'])
  refine ⟨γ, hγ.1, fun ρ hρ => ?_⟩
  let : IsProbabilityMeasure ρ := hρ.1.1
  exact stochastic_order_antisymm (hγ.2 ρ hρ) (heq ▸ hs.2 ρ hρ)

end Phi44.Proofs
