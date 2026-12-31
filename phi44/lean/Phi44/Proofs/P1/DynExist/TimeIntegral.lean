module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.AEMeasurableSequence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Algebra.Order.Chebyshev

/-!
# Time integrals of random continuous paths

For a process `q` whose paths are continuous on `[0, t]` and whose time slices are a.e. measurable, the time integral
`∫₀ᵗ q(s) ds` is a.e. measurable (limit of Riemann sums), and `𝔼(∫₀ᵗ q)² ≤ t² sup_s 𝔼 q(s)²` (Riemann sums and Fatou).
No joint measurability in `(s, ω)` is used.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

/-- Riemann sums of a continuous function on `[0, t]` converge to the integral. -/
theorem tendsto_riemann {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Set.Icc 0 t)) :
    Tendsto (fun n : ℕ => (t / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range (n + 1), f (j * t / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : IsCompact (Set.Icc (0 : ℝ) t) := isCompact_Icc
  have hε' : 0 < ε / (t + 1) := by positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf)
    (ε / (t + 1)) hε'
  obtain ⟨n0, hn0⟩ := exists_nat_gt (t / δ)
  refine ⟨n0, fun n hn => ?_⟩
  set N : ℝ := (n : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  have hn0N : t / δ < N := by
    have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hstep : t / N < δ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hn0N
    linarith
  set a : ℕ → ℝ := fun j => j * t / N with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have haN : a (n + 1) = t := by
    simp only [ha, hN]; push_cast; field_simp
  have hmono : ∀ j, a j ≤ a (j + 1) := fun j => by
    simp only [ha]; push_cast
    rw [div_le_div_iff_of_pos_right hNpos]; nlinarith
  have hsub : ∀ j ≤ n + 1, a j ∈ Set.Icc (0 : ℝ) t := fun j hj => by
    refine ⟨by simp only [ha]; positivity, ?_⟩
    simp only [ha]
    rw [div_le_iff₀ hNpos]
    have : (j : ℝ) ≤ N := by
      have : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
      simpa only [hN] using this
    nlinarith
  have hint : ∀ j ∈ Finset.range (n + 1), IntervalIntegrable f volume (a j) (a (j + 1)) := by
    intro j hj
    have hj' : j + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    refine ContinuousOn.intervalIntegrable_of_Icc (hmono j) (hf.mono ?_)
    exact Set.Icc_subset_Icc (hsub j (by omega)).1 (hsub (j + 1) hj').2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := a)
    (n := n + 1) (fun j hj => hint j (Finset.mem_range.mpr hj))
  rw [ha0, haN] at hsum
  rw [Real.dist_eq, ← hsum]
  have hpiece : ∀ j ∈ Finset.range (n + 1),
      |(∫ s in (a j)..(a (j + 1)), f s) - (t / N) * f (a j)| ≤ (t / N) * (ε / (t + 1)) := by
    intro j hj
    have hj' : j + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hlen : a (j + 1) - a j = t / N := by
      simp only [ha]; push_cast; ring
    have hconst : (∫ s in (a j)..(a (j + 1)), f (a j)) = (t / N) * f (a j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [← hconst, ← intervalIntegral.integral_sub (hint j hj) intervalIntegrable_const]
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (t + 1)) ?_).trans ?_
    · intro s hs
      rw [Set.uIoc_of_le (hmono j)] at hs
      have h1 := hsub j (by omega)
      have h2 := hsub (j + 1) hj'
      have hsI : s ∈ Set.Icc (0 : ℝ) t := ⟨h1.1.trans hs.1.le, hs.2.trans h2.2⟩
      have := hδf s hsI (a j) h1 (by
        rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith [hs.1, hs.2, hlen])
      rw [Real.dist_eq] at this
      exact (Real.norm_eq_abs _).le.trans this.le
    · rw [abs_of_nonneg (hlen ▸ (sub_nonneg.mpr (hmono j))), hlen]
      exact (mul_comm _ _).le
  have hRS : (t / N) * ∑ j ∈ Finset.range (n + 1), f (j * t / N) =
      ∑ j ∈ Finset.range (n + 1), (t / N) * f (a j) := by
    rw [Finset.mul_sum]
  rw [hRS, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j hj => (abs_sub_comm _ _).le.trans (hpiece j hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ((n + 1 : ℕ) : ℝ) = N := by simp [hN]
  rw [this]
  have : N * (t / N * (ε / (t + 1))) = t / (t + 1) * ε := by field_simp
  rw [this]
  have : t / (t + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Riemann sum of a path, as a function of `ω`. -/
noncomputable def riemannSum (q : ℝ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (t / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range (n + 1), q (j * t / ((n : ℝ) + 1)) ω

theorem aemeasurable_riemannSum {q : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ s ∈ Set.Icc 0 t, AEMeasurable (q s) P) (n : ℕ) : AEMeasurable (riemannSum q t n) P := by
  unfold riemannSum
  refine AEMeasurable.const_mul ?_ _
  refine Finset.aemeasurable_fun_sum _ fun j hj => hmeas _ ⟨by positivity, ?_⟩
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hN]
  have : (j : ℝ) ≤ n + 1 := by exact_mod_cast (Finset.mem_range.mp hj).le
  nlinarith

/-- The time integral of a process with continuous paths and a.e. measurable slices is a.e. measurable. -/
theorem aemeasurable_intervalIntegral {q : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun s => q s ω) (Set.Icc 0 t))
    (hmeas : ∀ s ∈ Set.Icc 0 t, AEMeasurable (q s) P) :
    AEMeasurable (fun ω => ∫ s in (0 : ℝ)..t, q s ω) P :=
  aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ) (aemeasurable_riemannSum ht hmeas)
    (hcont.mono fun _ hω => tendsto_riemann ht hω)

/-- `𝔼 (∫₀ᵗ q)² ≤ t² sup_s 𝔼 q(s)²` for a process with continuous paths and a.e. measurable slices. -/
theorem lintegral_sq_intervalIntegral_le {q : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun s => q s ω) (Set.Icc 0 t))
    (hmeas : ∀ s ∈ Set.Icc 0 t, AEMeasurable (q s) P) {B : ℝ≥0∞}
    (hB : ∀ s ∈ Set.Icc 0 t, ∫⁻ ω, ENNReal.ofReal (q s ω ^ 2) ∂P ≤ B) :
    ∫⁻ ω, ENNReal.ofReal ((∫ s in (0 : ℝ)..t, q s ω) ^ 2) ∂P ≤ ENNReal.ofReal (t ^ 2) * B := by
  have hf : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (riemannSum q t n ω ^ 2)) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable ((aemeasurable_riemannSum ht hmeas n).pow_const 2)
  have h1 := lintegral_liminf_le' (u := (atTop : Filter ℕ)) hf
  have h2 : ∀ᵐ ω ∂P, Filter.liminf (fun n => ENNReal.ofReal (riemannSum q t n ω ^ 2)) atTop =
      ENNReal.ofReal ((∫ s in (0 : ℝ)..t, q s ω) ^ 2) := by
    filter_upwards [hcont] with ω hω
    have := ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _).comp (tendsto_riemann ht hω)
    exact this.liminf_eq
  rw [lintegral_congr_ae h2] at h1
  refine h1.trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
  -- bound of the Riemann sums
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpt : ∀ ω, riemannSum q t n ω ^ 2 ≤ t ^ 2 / ((n : ℝ) + 1) *
      ∑ j ∈ Finset.range (n + 1), q (j * t / ((n : ℝ) + 1)) ω ^ 2 := fun ω => by
    unfold riemannSum
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
      (f := fun j => q (j * t / ((n : ℝ) + 1)) ω)
    rw [Finset.card_range] at this
    rw [mul_pow]
    have h3 : (t / ((n : ℝ) + 1)) ^ 2 * ((n + 1 : ℕ) * ∑ j ∈ Finset.range (n + 1),
        q (j * t / ((n : ℝ) + 1)) ω ^ 2) = t ^ 2 / ((n : ℝ) + 1) *
        ∑ j ∈ Finset.range (n + 1), q (j * t / ((n : ℝ) + 1)) ω ^ 2 := by
      push_cast; field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  calc ∫⁻ ω, ENNReal.ofReal (riemannSum q t n ω ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (t ^ 2 / ((n : ℝ) + 1)) *
          ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (q (j * t / ((n : ℝ) + 1)) ω ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (t ^ 2 / ((n : ℝ) + 1)) *
          ∑ j ∈ Finset.range (n + 1), ∫⁻ ω, ENNReal.ofReal (q (j * t / ((n : ℝ) + 1)) ω ^ 2) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum']
        intro j hj
        have hj' : j * t / ((n : ℝ) + 1) ∈ Set.Icc 0 t := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hN]
          have : (j : ℝ) ≤ n + 1 := by exact_mod_cast (Finset.mem_range.mp hj).le
          nlinarith
        exact ENNReal.measurable_ofReal.comp_aemeasurable ((hmeas _ hj').pow_const 2)
    _ ≤ ENNReal.ofReal (t ^ 2 / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range (n + 1), B := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j hj => hB _ ?_)
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hN]
        have : (j : ℝ) ≤ n + 1 := by exact_mod_cast (Finset.mem_range.mp hj).le
        nlinarith
    _ = ENNReal.ofReal (t ^ 2) * B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        congr 1
        field_simp

end Process

end Phi44.Proofs.DynExist
