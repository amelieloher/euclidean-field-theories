module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Averages over a short time

`avg κ f t z = ∫₀¹ f(t+κσ,z) dσ = κ⁻¹∫_t^{t+κ} f(s,z) ds`. The average of a continuous function has a continuous derivative in `t`, and its derivatives in `z` are the averages of the derivatives.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] noncomputable def avg (κ : ℝ) (f : ℝ → E → F) (t : ℝ) (z : E) : F := ∫ σ in (0 : ℝ)..1, f (t + κ * σ) z

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem avg_zero [CompleteSpace F] (f : ℝ → E → F) (t : ℝ) (z : E) : avg 0 f t z = f t z := by simp [avg]

omit [NormedSpace ℝ E] in
theorem continuous_avg {f : ℝ → E → F} (hf : Continuous (Function.uncurry f)) : Continuous fun p : ℝ × ℝ × E => avg p.1 f p.2.1 p.2.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : ℝ × ℝ × E) σ => f (p.2.1 + p.1 * σ) p.2.2) ?_ 0 1
  exact hf.comp (by fun_prop : Continuous fun q : (ℝ × ℝ × E) × ℝ => (q.1.2.1 + q.1.1 * q.2, q.1.2.2))

omit [NormedSpace ℝ E] in
theorem tendsto_avg [CompleteSpace F] {f : ℝ → E → F} (hf : Continuous (Function.uncurry f)) (t : ℝ) (z : E) : Tendsto (fun κ => avg κ f t z) (𝓝[>] 0) (𝓝 (f t z)) := by
  have h : Tendsto (fun κ : ℝ => avg κ f t z) (𝓝 0) (𝓝 (avg 0 f t z)) := ((continuous_avg hf).comp (by fun_prop : Continuous fun κ : ℝ => (κ, t, z))).tendsto 0
  rw [avg_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem norm_avg_le {f : ℝ → E → F} {z : E} {K : ℝ} (h : ∀ t, ‖f t z‖ ≤ K) (κ t : ℝ) : ‖avg κ f t z‖ ≤ K := by
  simpa [avg] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun σ => f (t + κ * σ) z) fun σ _ => h _

theorem hasFDerivAt_avg [LocallyCompactSpace E] {f : ℝ → E → F} {f' : ℝ → E → E →L[ℝ] F} (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f')) (h : ∀ t z, HasFDerivAt (f t) (f' t z) z) (κ t : ℝ) (z : E) :
    HasFDerivAt (avg κ f t) (avg κ f' t z) z := by
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds z
  have hc : Continuous fun p : ℝ × E => f' (t + κ * p.1) p.2 := hf'.comp (by fun_prop : Continuous fun p : ℝ × E => (t + κ * p.1, p.2))
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hVc).exists_bound_of_continuousOn hc.continuousOn
  have hcz (x : E) : Continuous fun σ : ℝ => f (t + κ * σ) x := hf.comp (by fun_prop : Continuous fun σ : ℝ => (t + κ * σ, x))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => K) hV (.of_forall fun x => (hcz x).aestronglyMeasurable) ((hcz z).intervalIntegrable _ _)
    (hc.comp (by fun_prop : Continuous fun σ : ℝ => (σ, z))).aestronglyMeasurable (.of_forall fun σ hσ x hx => ?_) intervalIntegrable_const (.of_forall fun σ _ x _ => h _ x)
  rw [Set.uIoc_of_le zero_le_one] at hσ
  exact hK (σ, x) ⟨⟨hσ.1.le, hσ.2⟩, hx⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem hasDerivAt_avg [CompleteSpace F] {f : ℝ → E → F} {κ : ℝ} (hκ : 0 < κ) (z : E) (hf : Continuous fun t => f t z) (t : ℝ) :
    HasDerivAt (fun s => avg κ f s z) (κ⁻¹ • (f (t + κ) z - f t z)) t := by
  have e (s : ℝ) : avg κ f s z = κ⁻¹ • ((∫ u in (0 : ℝ)..(s + κ), f u z) - ∫ u in (0 : ℝ)..s, f u z) := by
    have h1 := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun u => f u z) hκ.ne' s
    rw [avg]
    simp only [add_comm s]
    rw [h1, intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    simp [add_comm]
  simp only [e]
  have h2 (s : ℝ) : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, f u z) (f s z) s := (hf.integral_hasStrictDerivAt 0 s).hasDerivAt
  exact ((HasDerivAt.comp_add_const t κ (h2 (t + κ))).sub (h2 t)).const_smul κ⁻¹

/-- The difference quotient of the clamped function is bounded by the bound of the derivative. -/
theorem norm_quotient_le {T K : ℝ} {g : ℝ → ℝ} {g' : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t) (hK : ∀ t ∈ Set.Ioo 0 T, |g' t| ≤ K) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hst : s ≤ t) : |g t - g s| ≤ K * (t - s) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g g' hlt (hg.mono (Set.Icc_subset_Icc hs.1 ht.2)) fun x hx => hd x ⟨hs.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
    have h1 := hK c ⟨hs.1.trans_lt hc.1, hc.2.trans_le ht.2⟩
    have h2 : 0 < t - s := sub_pos.2 hlt
    rwa [he, abs_div, abs_of_pos h2, div_le_iff₀ h2] at h1

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Joint continuity from continuity in `t` and a local Lipschitz bound in `z`. -/
theorem continuousOn_of_lipschitz {D : Set ℝ} {f : ℝ → E → F} (h1 : ∀ z, ContinuousOn (fun t => f t z) D) (h2 : ∀ z, ∃ K : ℝ, ∃ ρ > 0, ∀ t ∈ D, ∀ y, ‖y - z‖ ≤ ρ → ‖f t y - f t z‖ ≤ K * ‖y - z‖) :
    ContinuousOn (Function.uncurry f) (D ×ˢ Set.univ) := by
  rintro ⟨t, z⟩ ⟨ht, -⟩
  obtain ⟨K, ρ, hρ, h⟩ := h2 z
  have a1 : Tendsto (fun p : ℝ × E => f p.1 z) (𝓝[D ×ˢ Set.univ] (t, z)) (𝓝 (f t z)) :=
    (h1 z t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (t, z)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun p hp => hp.1⟩)
  have a2 : Tendsto (fun p : ℝ × E => K * ‖p.2 - z‖) (𝓝[D ×ˢ Set.univ] (t, z)) (𝓝 0) := by
    have : Tendsto (fun p : ℝ × E => K * ‖p.2 - z‖) (𝓝 (t, z)) (𝓝 (K * ‖z - z‖)) := (by fun_prop : Continuous fun p : ℝ × E => K * ‖p.2 - z‖).tendsto (t, z)
    rw [sub_self, norm_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have a3 : ∀ᶠ p : ℝ × E in 𝓝[D ×ˢ Set.univ] (t, z), ‖f p.1 p.2 - f p.1 z‖ ≤ K * ‖p.2 - z‖ := by
    have hb : ∀ᶠ p : ℝ × E in 𝓝 (t, z), ‖p.2 - z‖ < ρ := (by fun_prop : Continuous fun p : ℝ × E => ‖p.2 - z‖).tendsto (t, z) |>.eventually_lt_const (by simpa using hρ)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with p hp hq using h _ hq.1 _ hp.le
  have a4 := (squeeze_zero_norm' a3 a2).add a1
  simpa [ContinuousWithinAt, Function.uncurry_def] using a4

end Phi44Eps.Proofs.Transfer
