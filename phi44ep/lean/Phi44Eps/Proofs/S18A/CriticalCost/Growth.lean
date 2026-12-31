module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# The sum over blocks (paper `paper/phi44eps.tex`, lines 7859–7867)

Real analysis for the proof of Proposition 18.3, in the variable `u = log R`.

* `eventually_rate`: if a function grows by `A` over every late interval of length `K`, up to an error `B`, then its rate `M(u)/u` is eventually within `B/K + δ` of `A/K`.
* `exists_tendsto_rate`, `tendsto_of_rate`: if this holds for all large `K` with bounds that tend to zero, then the numbers `A_K/K` converge, and every such rate converges to their limit.
-/

public section

open Filter Topology

namespace Phi44Eps.Proofs.CriticalGrowth

/-- The sum over `j` consecutive blocks. -/
private theorem abs_blocks_le {M : ℝ → ℝ} {A B K u₀ : ℝ} (hK : 0 < K) (h : ∀ u, u₀ ≤ u → |M (u + K) - M u - A| ≤ B) {v : ℝ} (hv : u₀ ≤ v) (j : ℕ) :
    |M (v + j * K) - M v - j * A| ≤ j * B := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (v + j * K) (hv.trans (le_add_of_nonneg_right (by positivity)))
    have e : v + ((j + 1 : ℕ) : ℝ) * K = v + j * K + K := by push_cast; ring
    rw [e]
    push_cast
    rw [abs_le] at *
    constructor <;> linarith [ih.1, ih.2, h1.1, h1.2]

/-- **The rate of growth, read from blocks of length `K`** (lines 7859–7866). -/
theorem eventually_rate {M : ℝ → ℝ} {A B K D u₀ δ : ℝ} (hK : 0 < K) (hu₀ : 0 ≤ u₀) (h : ∀ u, u₀ ≤ u → |M (u + K) - M u - A| ≤ B) (hD : ∀ u, u₀ ≤ u → u ≤ u₀ + K → |M u| ≤ D)
    (hδ : 0 < δ) : ∀ᶠ u in atTop, |M u / u - A / K| ≤ B / K + δ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h u₀ le_rfl)
  filter_upwards [eventually_ge_atTop u₀, eventually_gt_atTop 0, eventually_ge_atTop ((D + |A| * ((u₀ + K) / K)) / δ)] with u h1 h2 h3
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(u - u₀) / K⌋₊ := ⟨_, rfl⟩
  have j1 : j * K ≤ u - u₀ := (le_div_iff₀ hK).1 (hj ▸ Nat.floor_le (div_nonneg (by linarith) hK.le))
  have j2 : u - u₀ < (j + 1) * K := (div_lt_iff₀ hK).1 (hj ▸ Nat.lt_floor_add_one _)
  have h4 := abs_blocks_le hK h (v := u - j * K) (by linarith) j
  have h5 := hD (u - j * K) (by linarith) (by linarith)
  rw [sub_add_cancel] at h4
  have h6 : |u / K - j| ≤ (u₀ + K) / K := by
    have e : u / K - j = (u - j * K) / K := by field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hK.le)]
    gcongr
    linarith
  have h7 : (j : ℝ) * B ≤ u / K * B := mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).2 (by linarith)) hB
  have h8 : |A * (u / K - j)| ≤ |A| * ((u₀ + K) / K) := by
    rw [abs_mul]
    gcongr
  have h9 := (div_le_iff₀ hδ).1 h3
  have key : |M u - A * (u / K)| ≤ (B / K + δ) * u := by
    have e : (B / K + δ) * u = u / K * B + u * δ := by ring
    rw [e]
    rw [abs_le] at *
    constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2, h8.1, h8.2]
  have e : M u / u - A / K = (M u - A * (u / K)) / u := by field_simp
  rwa [e, abs_div, abs_of_pos h2, div_le_iff₀ h2]

/-- The rates `a_K` converge if one function has all of them as approximate rates (line 7867). -/
theorem exists_tendsto_rate {f a b : ℝ → ℝ} {K₀ : ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ K, K₀ ≤ K → ∀ δ > 0, ∀ᶠ u in atTop, |f u - a K| ≤ b K + δ) :
    ∃ γ, Tendsto a atTop (𝓝 γ) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun η hη => ?_⟩)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)))
  refine ⟨a '' Set.Ici (max K₀ K₁), image_mem_map (Ici_mem_atTop _), ?_⟩
  rintro _ ⟨K, hK, rfl⟩ _ ⟨K', hK', rfl⟩
  obtain ⟨u, h1, h2⟩ := ((h K ((le_max_left _ _).trans hK) (η / 8) (by positivity)).and (h K' ((le_max_left _ _).trans hK') (η / 8) (by positivity))).exists
  have h3 := hK₁ K ((le_max_right _ _).trans hK)
  have h4 := hK₁ K' ((le_max_right _ _).trans hK')
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Every function with the approximate rates `a_K` converges to the limit of these numbers (line 7867). -/
theorem tendsto_of_rate {f a b : ℝ → ℝ} {K₀ γ : ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ K, K₀ ≤ K → ∀ δ > 0, ∀ᶠ u in atTop, |f u - a K| ≤ b K + δ)
    (ha : Tendsto a atTop (𝓝 γ)) : Tendsto f atTop (𝓝 γ) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨K, h1, h2, h3⟩ := ((hb.eventually (gt_mem_nhds (show 0 < η / 4 by positivity))).and
    ((Metric.tendsto_nhds.1 ha (η / 4) (by positivity)).and (eventually_ge_atTop K₀))).exists
  filter_upwards [h K h3 (η / 4) (by positivity)] with u hu
  rw [Real.dist_eq, abs_lt] at *
  rw [abs_le] at hu
  constructor <;> linarith [hu.1, hu.2, h2.1, h2.2]

/-- The error of a block, divided by its length, tends to zero (line 7867). -/
theorem tendsto_blockError (C : ℝ) : Tendsto (fun K : ℝ => (C + C * Real.log (1 + K)) / K) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℝ => Real.log (1 + K) / K) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    simp only [Function.comp_apply, id_eq]
    field_simp
    ring
  have h2 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C).add (h1.const_mul C)
  rw [mul_zero, add_zero] at h2
  exact h2.congr fun K => by ring

end Phi44Eps.Proofs.CriticalGrowth
