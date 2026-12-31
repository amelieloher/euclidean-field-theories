module

public import SigmaModel.Proofs.Euclid.Core.Weighted
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Exhaustion by smooth cutoffs (P2:L2491–2493)

Adapted from the formalization of the four-dimensional model, lean/Phi44/Proofs/S12/OneForm/Cutoff.lean and
WeightedApproximation.lean.
-/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidCore

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[expose] def baseBump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩

@[expose] def cutoff (n : ℕ) (z : E) : ℝ :=
  ((baseBump (E := E)) : E → ℝ) (((n : ℝ) + 1)⁻¹ • z)

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoff (E := E) n) :=
  (baseBump (E := E)).contDiff.comp (contDiff_id.const_smul _)

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff (E := E) n) :=
  (baseBump (E := E)).hasCompactSupport.comp_smul (c := ((n : ℝ) + 1)⁻¹)
    (by positivity)

theorem cutoff_range (n : ℕ) (z : E) : 0 ≤ cutoff n z ∧ cutoff n z ≤ 1 :=
  ⟨baseBump.nonneg, baseBump.le_one⟩

private theorem cutoff_eventually_one (z : E) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ ball z 1, cutoff n w = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖z‖ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn w hw
  have hn' : 0 < (n : ℝ) + 1 := by positivity
  have hnorm : ‖w‖ ≤ (n : ℝ) + 1 := by
    calc
      ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - z) z
      _ ≤ ‖z‖ + 1 := by
        have hdist : ‖w - z‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hw
        linarith only [hdist]
      _ ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  apply baseBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)]
  change ((n : ℝ) + 1)⁻¹ * ‖w‖ ≤ 1
  rwa [inv_mul_eq_div, div_le_one hn']

theorem cutoff_eventually_eq_one (z : E) : ∀ᶠ n : ℕ in atTop, cutoff n z = 1 :=
  (cutoff_eventually_one z).mono fun _ hn => hn z (mem_ball_self zero_lt_one)

theorem cutoff_deriv_eventually_zero (z v : E) :
    ∀ᶠ n : ℕ in atTop, fderiv ℝ (cutoff n) z v = 0 := by
  filter_upwards [cutoff_eventually_one z] with n hn
  have he : cutoff n =ᶠ[𝓝 z] fun _ => 1 :=
    Filter.Eventually.mono (ball_mem_nhds z zero_lt_one) fun w hw => hn w hw
  simp [he.fderiv_eq]

theorem cutoff_deriv_bound (v : E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, |fderiv ℝ (cutoff n) z v| ≤ B := by
  have hs : Continuous (fun z => fderiv ℝ ((baseBump (E := E)) : E → ℝ) z v) :=
    ((baseBump (E := E)).contDiff (n := (⊤ : ℕ∞))).continuous_fderiv
      (by simp) |>.clm_apply continuous_const
  obtain ⟨B, hB⟩ := hs.bounded_above_of_compact_support
    (baseBump.hasCompactSupport.fderiv_apply ℝ v)
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun n z => ?_⟩
  let r := ((n : ℝ) + 1)⁻¹
  let T : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ _
  have hr : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have he : fderiv ℝ (cutoff n) z v =
      r * fderiv ℝ ((baseBump (E := E)) : E → ℝ) (T z) v := by
    change fderiv ℝ (((baseBump (E := E)) : E → ℝ) ∘ T) z v = _
    rw [fderiv_comp _ (baseBump.contDiff.differentiable (n := ↑(⊤ : ℕ∞)) (by simp) _)
      T.differentiableAt, ContinuousLinearMap.comp_apply, T.fderiv]
    change fderiv ℝ ((baseBump (E := E)) : E → ℝ) (T z) (r • v) = _
    rw [map_smul]
    rfl
  rw [he, abs_mul, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_right hr₁ (abs_nonneg _)).trans (by
    simpa only [one_mul, Real.norm_eq_abs] using hB (T z))

end

section Multiplier

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Multiplying by bounded measurable scalars preserves square integrability. -/
theorem bounded_mul_memLp {f w : α → ℝ} (hf : MemLp f 2 μ) {C : ℝ}
    (hw : AEStronglyMeasurable w μ) (hb : ∀ z, |w z| ≤ C) :
    MemLp (fun z => w z * f z) 2 μ := by
  refine hf.of_le_mul (c := C) (hw.mul hf.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

/-- Uniformly bounded multipliers tending to zero pointwise act strongly on L². -/
theorem bounded_mul_limit_zero {f : α → ℝ} (hf : MemLp f 2 μ)
    {w : ℕ → α → ℝ} {C : ℝ} (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hb : ∀ n z, |w n z| ≤ C) (ht : ∀ z, Tendsto (fun n => w n z) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (fun z => w n z * f z) 2 μ).toReal) atTop (𝓝 0) := by
  have hm n := bounded_mul_memLp hf (hw n) (hb n)
  apply tendsto_realLp_zero hm
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have h := tendsto_integral_of_dominated_convergence
    (fun z => C ^ 2 * f z ^ 2)
    (fun n => (hm n).aestronglyMeasurable.pow (2 : ℕ))
    (hi.const_mul (C ^ 2))
    (fun n => ae_of_all _ fun z => by
      change ‖(w n z * f z) ^ 2‖ ≤ C ^ 2 * f z ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (w n z)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb n z) 2)
        (sq_nonneg _))
    (ae_of_all _ fun z => ((ht z).mul tendsto_const_nhds).pow 2)
  simpa using h

/-- Triangle inequality for real L² norms, with finiteness supplied by membership. -/
theorem realLp_add_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f + g) 2 μ).toReal ≤
      (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

end Multiplier

section CutoffL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem cutoff_mul_memLp {f : E → ℝ} (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (fun z => cutoff n z * f z) 2 μ :=
  bounded_mul_memLp hf (cutoff_smooth n).continuous.aestronglyMeasurable fun z => by
    rw [abs_of_nonneg (cutoff_range n z).1]
    exact (cutoff_range n z).2

theorem cutoff_deriv_mul_memLp {f : E → ℝ} (hf : MemLp f 2 μ) (n : ℕ) (v : E) :
    MemLp (fun z => fderiv ℝ (cutoff n) z v * f z) 2 μ := by
  obtain ⟨B, _, hB⟩ := cutoff_deriv_bound v
  exact bounded_mul_memLp hf
    (((cutoff_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.aestronglyMeasurable) (hB n)

theorem cutoff_mul_limit {f : E → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n => (eLpNorm (fun z => f z - cutoff n z * f z) 2 μ).toReal)
      atTop (𝓝 0) := by
  have ht := bounded_mul_limit_zero hf (w := fun n z => 1 - cutoff n z) (C := 1)
    (fun n => (continuous_const.sub (cutoff_smooth n).continuous).aestronglyMeasurable)
    (fun n z => by
      have hh := cutoff_range n z
      rw [abs_of_nonneg (by linarith only [hh.2])]
      linarith only [hh.1])
    (fun z => tendsto_const_nhds.congr' ((cutoff_eventually_eq_one z).mono
      fun n hn => by change 0 = 1 - cutoff n z; rw [hn, sub_self]))
  simpa only [sub_mul, one_mul] using ht

theorem cutoff_deriv_mul_limit {f : E → ℝ} (hf : MemLp f 2 μ) (v : E) :
    Tendsto (fun n => (eLpNorm (fun z => fderiv ℝ (cutoff n) z v * f z) 2 μ).toReal)
      atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := cutoff_deriv_bound v
  exact bounded_mul_limit_zero hf
    (fun n => ((cutoff_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.aestronglyMeasurable)
    hB (fun z => tendsto_const_nhds.congr'
      ((cutoff_deriv_eventually_zero z v).mono fun _ hn => hn.symm))

/-- Cutoff errors in the product rule tend to zero in the squared-integrable norm. -/
theorem cutoff_jet_limit {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (v : E) :
    Tendsto (fun n => (eLpNorm (fun z =>
      g z - (cutoff n z * g z + fderiv ℝ (cutoff n) z v * f z)) 2 μ).toReal)
      atTop (𝓝 0) := by
  apply squeeze_zero (g := fun n =>
    (eLpNorm (fun z => g z - cutoff n z * g z) 2 μ).toReal +
    (eLpNorm (fun z => fderiv ℝ (cutoff n) z v * f z) 2 μ).toReal)
    (fun _ => ENNReal.toReal_nonneg)
  · intro n
    have h1 := hg.sub (cutoff_mul_memLp hg n)
    have h2 := (cutoff_deriv_mul_memLp hf n v).neg
    have he : (fun z => g z - (cutoff n z * g z + fderiv ℝ (cutoff n) z v * f z)) =
        (fun z => g z - cutoff n z * g z) + -(fun z => fderiv ℝ (cutoff n) z v * f z) := by
      funext z
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    rw [he]
    exact (realLp_add_le h1 h2).trans_eq (by rw [eLpNorm_neg]; rfl)
  · simpa using (cutoff_mul_limit hg).add (cutoff_deriv_mul_limit hf v)

end CutoffL2

end SigmaModel.EuclidCore

