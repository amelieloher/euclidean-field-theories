module

public import Phi44.Proofs.P1.Couple.GridTail
public import Phi44.Defs.S1314.Symbol
public import Phi44.Defs.P1.LatticeOps
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Removing a continuous cutoff from the tested grid weight at paper line 3352. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def cutoff (δ : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  min 1 (max 0 ((euclidNorm p - δ) / δ))

private theorem cutoff_nonneg {δ : ℝ} (p : Fin 4 → ℝ) : 0 ≤ cutoff δ p :=
  le_min zero_le_one (le_max_left _ _)

private theorem cutoff_le_one (δ : ℝ) (p : Fin 4 → ℝ) : cutoff δ p ≤ 1 :=
  min_le_left _ _

private theorem cutoff_eq_one {δ : ℝ} (hδ : 0 < δ) {p : Fin 4 → ℝ}
    (hp : 2 * δ ≤ euclidNorm p) : cutoff δ p = 1 := by
  apply min_eq_left
  exact ((le_div_iff₀ hδ).2 (by linarith only [hp])).trans (le_max_right _ _)

private theorem cutoff_continuous (δ : ℝ) : Continuous (cutoff δ) := by
  have hn : Continuous euclidNorm :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  exact continuous_const.min (continuous_const.max ((hn.sub continuous_const).div_const δ))

private theorem euclidNorm_zero : euclidNorm (0 : Fin 4 → ℝ) = 0 := by
  simp [euclidNorm]

private theorem cutoff_mul_continuousOn {δ : ℝ} (hδ : 0 < δ)
    {F : (Fin 4 → ℝ) → ℝ} (hF : ContinuousOn F (brillouinZone \ {0})) :
    ContinuousOn (fun p => cutoff δ p * F p) brillouinZone := by
  intro p hp
  by_cases hz : p = 0
  · subst p
    have hn : Continuous euclidNorm :=
      (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
    have he : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), euclidNorm q < δ := by
      exact (hn.continuousAt (x := 0)).eventually
        (show Iio δ ∈ 𝓝 (euclidNorm 0) by rw [euclidNorm_zero]; exact gt_mem_nhds hδ)
    have hzero : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), cutoff δ q * F q = 0 := by
      filter_upwards [he] with q hq
      have hh : (euclidNorm q - δ) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.le) hδ.le
      simp only [cutoff, max_eq_left hh, min_eq_right zero_le_one, zero_mul]
    exact (continuousAt_const.congr_of_eventuallyEq hzero).continuousWithinAt
  · have hs : brillouinZone \ ({0} : Set (Fin 4 → ℝ)) ∈ 𝓝[brillouinZone] p := by
      have hh : ({0}ᶜ : Set (Fin 4 → ℝ)) ∈ 𝓝 p :=
        isClosed_singleton.isOpen_compl.mem_nhds hz
      exact inter_mem_nhdsWithin _ hh
    exact (cutoff_continuous δ).continuousWithinAt.mul
      ((hF p ⟨hp, hz⟩).mono_of_mem_nhdsWithin hs)

/-- The upper estimate for the singular Riemann sum. The term near zero is
bounded by the discrete inverse square sum and tends to zero with the cutoff. -/
public theorem coupling_singular_grid_upper
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (hN : Tendsto N atTop atTop)
    (hgrid : ∀ F : (Fin 4 → ℝ) → ℝ, ContinuousOn F brillouinZone →
      Tendsto (fun m => (N m : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (N m), F (torusMomentumBZ j)) atTop
        (𝓝 ((2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, F p)))
    {F : (Fin 4 → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ContinuousOn F (brillouinZone \ {0})) (hint : IntegrableOn F brillouinZone)
    (hdom : ∀ m (j : TorusSite (N m)), 0 ≤ F (torusMomentumBZ j) ∧
      F (torusMomentumBZ j) ≤ K * (momNorm j ^ 2)⁻¹)
    (hpos : ∀ p ∈ brillouinZone, 0 ≤ F p) :
    ∀ ε > 0, ∀ᶠ m in atTop,
      (N m : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite (N m), F (torusMomentumBZ j)) ≤
        (2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, F p) + ε := by
  intro ε hε
  let δ := min 1 (ε / (1280 * (K + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hsmall : K * (40 * (4 * δ) ^ 2) ≤ ε / 2 := by
    have hδ₂ : δ * (1280 * (K + 1)) ≤ ε := by
      exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hsq := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ K * δ by positivity)
    nlinarith only [hδ₂, hsq, hδ.le]
  let Fc (p : Fin 4 → ℝ) := cutoff δ p * F p
  have hc : ContinuousOn Fc brillouinZone := cutoff_mul_continuousOn hδ hF
  have hmono : (∫ p in brillouinZone, Fc p) ≤ ∫ p in brillouinZone, F p := by
    refine setIntegral_mono_on (hc.integrableOn_compact isCompact_Icc) hint
      isClosed_Icc.measurableSet fun p hp => ?_
    exact mul_le_of_le_one_left (hpos p hp) (cutoff_le_one _ _)
  have he := (hgrid Fc hc).eventually (gt_mem_nhds
    (lt_add_of_pos_right _ (half_pos hε)))
  have hi : Tendsto (fun m => (N m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [he, hi.eventually (gt_mem_nhds (half_pos hδ))] with m hm hmesh
  let f (j : TorusSite (N m)) := F (torusMomentumBZ j)
  let c (j : TorusSite (N m)) := Fc (torusMomentumBZ j)
  let s := Finset.univ.filter (fun j : TorusSite (N m) => momNorm j ≤ 2 * δ)
  have htail (j : TorusSite (N m)) :
      f j - c j ≤ if j ∈ s then K * (momNorm j ^ 2)⁻¹ else 0 := by
    split_ifs with hj
    · exact (sub_le_self _ (mul_nonneg (cutoff_nonneg _) (hdom m j).1)).trans (hdom m j).2
    · have hnot : ¬ momNorm j ≤ 2 * δ := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hre : 2 * δ ≤ euclidNorm (torusMomentumBZ j) := (lt_of_not_ge hnot).le
      simp only [f, c, Fc, cutoff_eq_one hδ hre, one_mul, sub_self, le_refl]
  have hsum : (∑ j, f j) - ∑ j, c j ≤ K * ∑ j ∈ s, (momNorm j ^ 2)⁻¹ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_le_sum fun j _ => by simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using htail j
  have htail' := coupling_grid_inverse_square_small_ball (N m) (show 0 ≤ 2 * δ by positivity)
  have hmesh' : 2 * δ + 2 * (N m : ℝ)⁻¹ ≤ 4 * δ := by linarith only [hmesh, hδ]
  have hs₀ : 0 ≤ 2 * δ + 2 * (N m : ℝ)⁻¹ := by positivity
  have hscaled :
      (N m : ℝ)⁻¹ ^ 4 * ((∑ j, f j) - ∑ j, c j) ≤ K * (40 * (4 * δ) ^ 2) := by
    calc
      _ ≤ (N m : ℝ)⁻¹ ^ 4 * (K * ∑ j ∈ s, (momNorm j ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = K * ((N m : ℝ)⁻¹ ^ 4 * ∑ j ∈ s, (momNorm j ^ 2)⁻¹) := by ring
      _ ≤ K * (40 * (2 * δ + 2 * (N m : ℝ)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left htail' hK
      _ ≤ _ := by gcongr
  rw [mul_sub] at hscaled
  have hh := mul_le_mul_of_nonneg_left hmono (sq_nonneg ((2 * Real.pi)⁻¹ ^ 2))
  change (N m : ℝ)⁻¹ ^ 4 * ∑ j, c j < _ at hm
  change (N m : ℝ)⁻¹ ^ 4 * ∑ j, f j ≤ _
  linarith only [hscaled, hm, hh, hsmall, hε]

end Phi44.Proofs
