module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Calculus
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of Laplace and Stieltjes transforms

Proofs of `LaplaceTransformLimit.Stmt` (paper lines 5774–5776) and `StieltjesTransformLimit.Stmt` (line 9411). Both use one form of Helly's theorem, `helly`: the map
`x ↦ 1/(1+x)` carries measures on `[0,∞)` to measures on the compact interval `[0,1]`, and the mass that escapes to infinity goes to the point `0`, where it is dropped.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

namespace LaplaceTransforms

/-- A continuous function on `[0,∞)` that vanishes at infinity, in the coordinate `y = 1/(1+x)`. -/
private noncomputable def pull (F : ℝ → ℝ) (y : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun y => F (max 0 (y⁻¹ - 1))) y

private theorem continuous_pull {F : ℝ → ℝ} (hc : ContinuousOn F (Ici 0)) (h0 : Tendsto F atTop (𝓝 0)) : Continuous (pull F) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) y).congr ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact (indicator_of_notMem (by simpa using le_of_lt hz) _).symm
  · have hz : pull F 0 = 0 := indicator_of_notMem (by simp) _
    rw [ContinuousAt, hz]
    refine (Tendsto.sup ?_ ?_).mono_left (nhdsLE_sup_nhdsGT (0 : ℝ)).ge
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (indicator_of_notMem (by simpa using hz) _).symm
    · have h1 : Tendsto (fun y : ℝ => max 0 (y⁻¹ - 1)) (𝓝[>] 0) atTop :=
        tendsto_atTop_mono (fun y => le_max_right _ _) (tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero)
      refine (h0.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (indicator_of_mem (s := Ioi (0 : ℝ)) hz fun y => F (max 0 (y⁻¹ - 1))).symm
  · have h1 : ContinuousAt (fun y : ℝ => max 0 (y⁻¹ - 1)) y :=
      continuousAt_const.max ((continuousAt_inv₀ hy.ne').sub continuousAt_const)
    have h2 : Continuous fun x : ℝ => F (max 0 x) := hc.comp_continuous (by fun_prop) fun x => le_max_left _ _
    have h3 : ContinuousAt (fun y : ℝ => F (max 0 (y⁻¹ - 1))) y := by
      have := h2.continuousAt.comp h1
      simpa [Function.comp_def] using this
    refine h3.congr ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact (indicator_of_mem (s := Ioi (0 : ℝ)) hz fun y => F (max 0 (y⁻¹ - 1))).symm

private theorem pull_apply (F : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : pull F (1 + x)⁻¹ = F x := by
  have h : (0 : ℝ) < (1 + x)⁻¹ := by positivity
  rw [pull, indicator_of_mem (mem_Ioi.2 h), inv_inv, add_sub_cancel_left, max_eq_right hx]

/-- **Helly's theorem** on `[0,∞)`, along an ultrafilter finer than `l`, for continuous test functions that vanish at infinity. -/
private theorem helly {ι : Type} (l : Filter ι) [l.NeBot] (ρ : ι → Measure ℝ) (M : ℝ)
    (h : ∀ᶠ i in l, IsFiniteMeasure (ρ i) ∧ ρ i (Iio 0) = 0 ∧ (ρ i).real univ ≤ M) :
    ∃ (U : Ultrafilter ι) (ρ' : Measure ℝ), ↑U ≤ l ∧ IsFiniteMeasure ρ' ∧ ρ' (Iio 0) = 0 ∧ ρ'.real univ ≤ M ∧
      ∀ F : ℝ → ℝ, Measurable F → ContinuousOn F (Ici 0) → Tendsto F atTop (𝓝 0) → (∃ C, ∀ x, 0 ≤ x → |F x| ≤ C) →
        Tendsto (fun i => ∫ x, F x ∂ρ i) U (𝓝 (∫ x, F x ∂ρ')) := by
  classical
  have hM : 0 ≤ M := by
    obtain ⟨i, _, _, hi⟩ := h.exists
    exact measureReal_nonneg.trans hi
  have hφ : Measurable fun x : ℝ => (1 + x)⁻¹ := by fun_prop
  let ν : ι → FiniteMeasure ℝ := fun i =>
    if hi : IsFiniteMeasure (ρ i) then ⟨(ρ i).map fun x => (1 + x)⁻¹, Measure.isFiniteMeasure_map _ _⟩ else 0
  have hν : ∀ i, IsFiniteMeasure (ρ i) → (ν i : Measure ℝ) = (ρ i).map fun x => (1 + x)⁻¹ := by
    intro i hi
    have h1 : ν i = ⟨(ρ i).map fun x => (1 + x)⁻¹, Measure.isFiniteMeasure_map _ _⟩ := dite_eq_left hi
    rw [h1]
    rfl
  have hK := isCompact_setOfPred_finiteMeasure_le_of_isCompact (E := ℝ) M.toNNReal (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hU : ↑(Ultrafilter.of l) ≤ l := Ultrafilter.of_le l
  have hmem : ∀ᶠ i in l, ν i ∈ {μ : FiniteMeasure ℝ | μ.mass ≤ M.toNNReal ∧ μ (Icc 0 1)ᶜ = 0} := by
    filter_upwards [h] with i hi
    obtain ⟨hf, hn, hm⟩ := hi
    constructor
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]
      change (ν i : Measure ℝ).real univ ≤ M
      rw [hν i hf, map_measureReal_apply hφ MeasurableSet.univ]
      exact hm
    · rw [FiniteMeasure.null_iff_toMeasure_null, hν i hf, Measure.map_apply hφ measurableSet_Icc.compl]
      refine measure_mono_null (fun x hx => ?_) hn
      by_contra hx0
      have hx1 : 0 ≤ x := by simpa using hx0
      exact hx ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  obtain ⟨ν', ⟨hν1, -⟩, hlim⟩ := hK.ultrafilter_le_nhds' ((Ultrafilter.of l).map ν) (hU hmem)
  have hψ : Measurable fun y : ℝ => max 0 (y⁻¹ - 1) := by fun_prop
  refine ⟨Ultrafilter.of l, ((ν' : Measure ℝ).restrict (Ioi 0)).map fun y => max 0 (y⁻¹ - 1), hU, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hψ measurableSet_Iio]
    convert measure_empty (μ := (ν' : Measure ℝ).restrict (Ioi 0))
    ext y
    simp
  · rw [map_measureReal_apply hψ MeasurableSet.univ]
    have h1 : (ν' : Measure ℝ).real univ ≤ M := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM] at hν1
      exact hν1
    refine le_trans ?_ h1
    rw [preimage_univ, measureReal_restrict_apply MeasurableSet.univ]
    exact measureReal_mono (subset_univ _)
  · intro F hFm hFc hF0 ⟨C, hC⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (pull F) (continuous_pull hFc hF0) C fun y => by
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · rw [pull, indicator_of_mem hy]
        exact hC _ (le_max_left _ _)
      · rw [pull, indicator_of_notMem hy, norm_zero]
        exact hC0
    have hg := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (show Tendsto ν (Ultrafilter.of l) (𝓝 ν') from hlim)) g
    have hr : ∫ x, F x ∂((ν' : Measure ℝ).restrict (Ioi 0)).map (fun y => max 0 (y⁻¹ - 1)) = ∫ y, g y ∂(ν' : Measure ℝ) := by
      rw [integral_map hψ.aemeasurable hFm.aestronglyMeasurable, ← integral_indicator measurableSet_Ioi]
      rfl
    rw [hr]
    refine hg.congr' ?_
    filter_upwards [hU h] with i hi
    obtain ⟨hf, hn, -⟩ := hi
    rw [hν i hf, integral_map hφ.aemeasurable g.continuous.aestronglyMeasurable]
    refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hn).mono fun x hx => ?_)
    exact pull_apply F (by simpa using hx)

end LaplaceTransforms

open LaplaceTransforms

/-- **Limits of Stieltjes transforms, by Helly's theorem** (paper line 9411). -/
public theorem stieltjesTransformLimit : Phi44Eps.StieltjesTransformLimit.Stmt := by
  intro ι l _ ρ S M h hS
  obtain ⟨U, ρ', hU, hf, hn, hm, hlim⟩ := helly l ρ M h
  refine ⟨ρ', hf, hn, hm, fun κ hκ => ?_⟩
  refine tendsto_nhds_unique ((hS κ hκ).mono_left hU) (hlim (fun x => (κ + x)⁻¹) (by fun_prop) ?_ ?_ ⟨κ⁻¹, fun x hx => ?_⟩)
  · exact ContinuousOn.inv₀ (by fun_prop) fun x hx => (add_pos_of_pos_of_nonneg hκ hx).ne'
  · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ κ tendsto_id)
  · rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ hκ (by linarith)

/-- **Limits of spectral measures** (paper lines 5774–5776). -/
public theorem laplaceTransformLimit : Phi44Eps.LaplaceTransformLimit.Stmt := by
  intro ι l _ σ Ls L M h hL
  obtain ⟨U, σ', hU, hf, hn, hm, hlim⟩ := helly l σ M (h.mono fun i hi => ⟨hi.1.isFiniteMeasure, hi.1.nonneg, hi.2.1⟩)
  -- the Laplace transform of the limit, for positive times
  have hpos : ∀ t : ℝ, 0 < t → L t = ∫ u, Real.exp (-u * t) ∂σ' := by
    intro t ht
    have h1 : Tendsto (fun u : ℝ => Real.exp (-u * t)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ht)
    refine tendsto_nhds_unique ((hL t ht.le).mono_left hU) ((hlim _ (by fun_prop) (by fun_prop) h1 ⟨1, fun u hu => ?_⟩).congr' ?_)
    · rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hu ht.le])
    · filter_upwards [hU h] with i hi using (hi.1.eq t ht.le).symm
  -- the difference quotient at `0` is bounded by the first moment
  have hdiff : ∀ t : ℝ, 0 < t → L 0 - L t ≤ M * t := by
    intro t ht
    refine le_of_tendsto ((hL 0 le_rfl).sub (hL t ht.le)) ?_
    filter_upwards [h] with i hi
    obtain ⟨hi1, -, hi3, hi4⟩ := hi
    have := hi1.isFiniteMeasure
    have hae : ∀ᵐ u ∂σ i, 0 ≤ u := (measure_eq_zero_iff_ae_notMem.1 hi1.nonneg).mono fun u hu => by simpa using hu
    have he : Integrable (fun u => Real.exp (-u * t)) (σ i) := by
      refine Integrable.of_bound (by fun_prop) 1 (hae.mono fun u hu => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hu ht.le])
    rw [hi1.eq 0 le_rfl, hi1.eq t ht.le]
    simp only [mul_zero, Real.exp_zero]
    rw [← integral_sub (integrable_const 1) he]
    calc ∫ u, (1 - Real.exp (-u * t)) ∂σ i ≤ ∫ u, u * t ∂σ i :=
          integral_mono ((integrable_const 1).sub he) (hi3.mul_const t) fun u => by
            change 1 - Real.exp (-u * t) ≤ u * t
            linarith [Real.add_one_le_exp (-u * t)]
      _ = (∫ u, u ∂σ i) * t := integral_mul_const t _
      _ ≤ M * t := mul_le_mul_of_nonneg_right hi4 ht.le
  have hanti : ∀ t : ℝ, 0 < t → L t ≤ L 0 := by
    intro t ht
    refine le_of_tendsto_of_tendsto (hL t ht.le) (hL 0 le_rfl) ?_
    filter_upwards [h] with i hi
    have := hi.1.isFiniteMeasure
    have hae : ∀ᵐ u ∂σ i, 0 ≤ u := (measure_eq_zero_iff_ae_notMem.1 hi.1.nonneg).mono fun u hu => by simpa using hu
    rw [hi.1.eq 0 le_rfl, hi.1.eq t ht.le]
    refine integral_mono_of_nonneg (.of_forall fun u => (Real.exp_pos _).le) (by simp) (hae.mono fun u hu => ?_)
    simpa using mul_nonneg hu ht.le
  -- no mass is lost: the transform of the limit is right at `0` too
  have hσ' : IsLaplaceTransform σ' fun t => ∫ u, Real.exp (-u * t) ∂σ' := ⟨hf, hn, fun _ _ => rfl⟩
  obtain ⟨hcont, -, -, -, -, -, hquot⟩ := laplaceTransformCalculus σ' _ hσ'
  have hzero : L 0 = ∫ u, Real.exp (-u * 0) ∂σ' := by
    have h1 : Tendsto L (𝓝[>] 0) (𝓝 (∫ u, Real.exp (-u * 0) ∂σ')) := by
      refine ((hcont 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (hpos t ht).symm
    have h2 : Tendsto L (𝓝[>] 0) (𝓝 (L 0)) := by
      have h3 : Tendsto (fun t : ℝ => L 0 - M * t) (𝓝[>] 0) (𝓝 (L 0)) := by
        have : Tendsto (fun t : ℝ => L 0 - M * t) (𝓝 0) (𝓝 (L 0 - M * 0)) := (by fun_prop : Continuous fun t : ℝ => L 0 - M * t).tendsto 0
        rw [mul_zero, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht using by linarith [hdiff t ht]
      · filter_upwards [self_mem_nhdsWithin] with t ht using hanti t ht
    exact tendsto_nhds_unique h2 h1
  have hae' : ∀ᵐ u ∂σ', 0 ≤ u := (measure_eq_zero_iff_ae_notMem.1 hn).mono fun u hu => by simpa using hu
  have hM : 0 ≤ M := measureReal_nonneg.trans hm
  have hmom : ∫⁻ u, ENNReal.ofReal u ∂σ' ≤ ENNReal.ofReal M := by
    refine le_of_tendsto hquot ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hzero, ← hpos t ht, div_le_iff₀ ht]
    exact hdiff t ht
  refine ⟨σ', ⟨hf, hn, fun t ht => ?_⟩, ?_, ?_⟩
  · rcases ht.eq_or_lt with rfl | ht
    · exact hzero
    · exact hpos t ht
  · exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hae').1 (hmom.trans_lt ENNReal.ofReal_lt_top).ne
  · rw [integral_eq_lintegral_of_nonneg_ae hae' (by fun_prop)]
    exact ENNReal.toReal_le_of_le_ofReal hM hmom

end Phi44Eps.Proofs
