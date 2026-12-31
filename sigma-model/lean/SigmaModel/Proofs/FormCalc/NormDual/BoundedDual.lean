module

public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Bounded positive tests in extended-norm duality, including infinite moments (L4926). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.FormCalc.NormDualTools

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A nonnegative function with finite bound belongs to every finite-exponent Lp. -/
theorem memLp_of_bounded_nonneg {f : X → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB : ∀ x, f x ≤ B) (p : ℝ≥0∞) : MemLp f p μ := by
  exact (memLp_const B).mono hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      change ‖f x‖ ≤ ‖B‖
      rw [Real.norm_eq_abs, abs_of_nonneg (h₀ x), Real.norm_eq_abs]
      exact (hB x).trans (le_abs_self B))

/-- The extended norm is bounded by a finite constant if all bounded positive tests
depending measurably on the function have pairing bounded by that constant. -/
theorem bounded_positive_dual {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {m C : ℝ} (hm : 1 < m)
    (h : ∀ v : ℝ → ℝ, Measurable v → (∀ x, 0 ≤ v x) → (∃ B, ∀ x, v x ≤ B) →
      eLpNorm (v ∘ f) (ENNReal.ofReal (m / (m - 1))) μ ≤ 1 →
      (∫⁻ x, ENNReal.ofReal (v (f x) * f x) ∂μ) ≤ ENNReal.ofReal C) :
    eLpNorm f (ENNReal.ofReal m) μ ≤ ENNReal.ofReal C := by
  let p := ENNReal.ofReal m
  let q := ENNReal.ofReal (m / (m - 1))
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m - 1 := by linarith
  let g (k : ℕ) (x : X) := min (f x) k
  have hg (k : ℕ) : Measurable (g k) := hf.min measurable_const
  have hg₀ (k : ℕ) (x : X) : 0 ≤ g k x := le_min (hf₀ x) (Nat.cast_nonneg _)
  have hgL (k : ℕ) : MemLp (g k) p μ :=
    memLp_of_bounded_nonneg (hg k) (hg₀ k) (fun x => min_le_right _ _) p
  have hbound (k : ℕ) : eLpNorm (g k) p μ ≤ ENNReal.ofReal C := by
    let N := lpNorm (g k) p μ
    have hN' : eLpNorm (g k) p μ = ENNReal.ofReal N := by
      dsimp [N]
      rw [← toReal_eLpNorm, ENNReal.ofReal_toReal (hgL k).eLpNorm_ne_top]
    rw [hN']
    by_cases hN : N = 0
    · simp [hN]
    have hN₀ : 0 < N := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hN)
    let c := (N ^ (m - 1))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hN₀ _)
    let v (s : ℝ) := c * (min (max s 0) k) ^ (m - 1)
    have hv : Measurable v :=
      measurable_const.mul
        ((measurable_id.max measurable_const).min measurable_const |>.pow_const _)
    have hv₀ (s : ℝ) : 0 ≤ v s :=
      mul_nonneg hc.le (Real.rpow_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg _)) _)
    have hvB : ∃ B, ∀ s, v s ≤ B :=
      ⟨c * (k : ℝ) ^ (m - 1), fun s => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_min (le_max_right _ _) (Nat.cast_nonneg _))
          (min_le_right _ _) hm₁.le) hc.le⟩
    have hvf : v ∘ f = c • (fun x => ‖g k x‖ ^ (m - 1)) := by
      funext x
      simp [v, g, max_eq_left (hf₀ x),
        Real.norm_eq_abs, abs_of_nonneg (hg₀ k x)]
    have hpow : eLpNorm (fun x => ‖g k x‖ ^ (m - 1)) q μ =
        eLpNorm (g k) p μ ^ (m - 1) := by
      rw [eLpNorm_norm_rpow _ (hg k).aestronglyMeasurable hm₁,
        ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hm₁.ne']
    have hvnorm : eLpNorm (v ∘ f) q μ ≤ 1 := by
      rw [hvf, eLpNorm_const_smul, hpow, hN']
      rw [Real.enorm_eq_ofReal hc.le, ENNReal.ofReal_rpow_of_nonneg hN₀.le hm₁.le,
        ← ENNReal.ofReal_mul hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hN₀ _).ne']
      simp
    have hmoment : (∫⁻ x, ENNReal.ofReal (g k x ^ m) ∂μ) = ENNReal.ofReal (N ^ m) := by
      have he := eLpNorm_eq_lintegral_rpow_enorm_toReal
        (f := g k) (μ := μ) (p := ENNReal.ofReal m)
        (by simpa using hm₀) ENNReal.ofReal_ne_top
        (hg k).aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hm₀.le] at he
      have he' := congrArg (fun a : ℝ≥0∞ => a ^ m) he
      simp only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hm₀.ne', ENNReal.rpow_one] at he'
      calc
        _ = ∫⁻ x, ‖g k x‖ₑ ^ m ∂μ := by
          apply lintegral_congr
          intro x
          rw [Real.enorm_eq_ofReal (hg₀ k x),
            ENNReal.ofReal_rpow_of_nonneg (hg₀ k x) hm₀.le]
        _ = _ := by rw [← he', ← show p = ENNReal.ofReal m from rfl, hN',
          ENNReal.ofReal_rpow_of_nonneg hN₀.le hm₀.le]
    have he : (∫⁻ x, ENNReal.ofReal (v (f x) * g k x) ∂μ) = ENNReal.ofReal N := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal c * ENNReal.ofReal (g k x ^ m) ∂μ := by
          apply lintegral_congr
          intro x
          rw [← ENNReal.ofReal_mul hc.le]
          congr 1
          change c * (min (max (f x) 0) k) ^ (m - 1) * g k x = _
          rw [max_eq_left (hf₀ x)]
          change c * (g k x) ^ (m - 1) * g k x = _
          rw [mul_assoc]
          apply congrArg (c * ·)
          calc
            (g k x) ^ (m - 1) * g k x =
                (g k x) ^ (m - 1) * (g k x) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (g k x) ^ m := by
              rw [← Real.rpow_add_of_nonneg (hg₀ k x) hm₁.le zero_le_one, sub_add_cancel]
        _ = ENNReal.ofReal N := by
          rw [lintegral_const_mul _ ((hg k).pow_const m |>.ennreal_ofReal), hmoment,
            ← ENNReal.ofReal_mul hc.le]
          congr 1
          dsimp [c]
          rw [← Real.rpow_neg hN₀.le, ← Real.rpow_add hN₀, show -(m - 1) + m = 1 by ring,
            Real.rpow_one]
    exact he.symm.le.trans ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (hv₀ _))).trans (h v hv hv₀ hvB hvnorm))
  have hlim : ∀ x, Tendsto (fun k : ℕ => g k x) atTop (𝓝 (f x)) := by
    intro x
    obtain ⟨k, hk⟩ := exists_nat_ge (f x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with j hj
    exact (min_eq_left (hk.trans (Nat.cast_le.mpr hj))).symm
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) (fun k => (hg k).aestronglyMeasurable)
    f hf.aestronglyMeasurable (Eventually.of_forall hlim)).trans (liminf_le_of_frequently_le
      (Frequently.of_forall hbound))

end SigmaModel.FormCalc.NormDualTools
