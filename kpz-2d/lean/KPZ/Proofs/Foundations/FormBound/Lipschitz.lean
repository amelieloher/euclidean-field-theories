module

public import KPZ.Statements.Foundations.GeneralAnalysis
public import Mathlib.Topology.MetricSpace.Lipschitz
import KPZ.Proofs.Foundations.FormBound.BridgeError
import KPZ.Proofs.Foundations.FormBound.Free
import KPZ.Proofs.Foundations.FormBound.HalfStep
import KPZ.Proofs.Foundations.FormBound.Iteration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The kernel norm bound for Lipschitz potentials

Integrate the split-kernel comparison against the input. Minkowski combines
the estimate for the weighted split step with the free contraction for the
Gaussian error. The exponential bound on short steps then iterates.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace KPZ.Foundations.FormBound

private theorem measurable_freeDensity_left {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    (x : Fin n → Plane) : Measurable (freeDensity α s x) := by
  let E := Fin n → Plane
  have hm : Measurable (fun p : E × E => freeDensity α s p.1 p.2) :=
    measurable_freeDensity α s
  have he : Measurable (fun y : E => (x, y)) := measurable_prodMk_left
  simpa only [Function.comp_def] using hm.comp he

private theorem lintegral_split_step {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    {w g : (Fin n → Plane) → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g)
    (x : Fin n → Plane) :
    (∫⁻ y, (∫⁻ z, freeDensity α s x z * (w z * freeDensity α s z y)) * g y) =
      freeAction α s (fun z => w z * freeAction α s g z) x := by
  let p := freeDensity α s x
  have hp : Measurable p := measurable_freeDensity_left α s x
  calc
    _ = ∫⁻ y, ∫⁻ z, p z * (w z * freeDensity α s z y) * g y := by
      refine lintegral_congr fun y => ?_
      exact (lintegral_mul_const _ (hp.mul (hw.mul
        ((measurable_freeDensity α s).comp measurable_prodMk_right)))).symm
    _ = ∫⁻ z, ∫⁻ y, p z * (w z * freeDensity α s z y) * g y := by
      refine lintegral_lintegral_swap ?_
      exact (((hp.comp measurable_snd).mul ((hw.comp measurable_snd).mul
        ((measurable_freeDensity α s).comp measurable_swap))).mul
        (hg.comp measurable_fst)).aemeasurable
    _ = _ := by
      refine lintegral_congr fun z => ?_
      have hm : Measurable (fun y => freeDensity α s z y * g y) :=
        (measurable_freeDensity_left α s z).mul hg
      change _ = p z * (w z * ∫⁻ y, freeDensity α s z y * g y)
      calc
        _ = ∫⁻ y, (p z * w z) * (freeDensity α s z y * g y) :=
          lintegral_congr fun y => by ac_rfl
        _ = _ := by rw [lintegral_const_mul _ hm, mul_assoc]

private theorem norm_sq_add_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {a b B : ℝ≥0∞} (ha : ∫⁻ x, f x ^ 2 ∂μ ≤ a ^ 2 * B)
    (hb : ∫⁻ x, g x ^ 2 ∂μ ≤ b ^ 2 * B) :
    ∫⁻ x, (f x + g x) ^ 2 ∂μ ≤ (a + b) ^ 2 * B := by
  have hs (z : ℝ≥0∞) : (z ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have ht (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have eq (z : ℝ≥0∞) : (z ^ 2 * B) ^ (1 / 2 : ℝ) = z * B ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hs]
  have h := ENNReal.lintegral_Lp_add_le (μ := μ) (p := 2) hf.aemeasurable hg.aemeasurable (by norm_num)
  simp only [Pi.add_apply, ENNReal.rpow_two] at h
  have h₁ := ENNReal.rpow_le_rpow ha (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  have h₂ := ENNReal.rpow_le_rpow hb (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rw [eq] at h₁ h₂
  have h₃ := h.trans (add_le_add h₁ h₂)
  rw [← add_mul] at h₃
  have h₄ := pow_le_pow_left' h₃ 2
  rwa [ht, mul_pow, ht] at h₄

/-- The nonnegative Lipschitz case of the form bound. -/
public theorem lipschitz_kernel_form_bound {n : ℕ} {V : (Fin n → Plane) → ℝ} {L : ℝ≥0}
    (hV : LipschitzWith L V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K) (hV₀ : ∀ x, 0 ≤ V x) (hΛ : 0 ≤ Λ)
    (hform : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2)
    (α : Fin n → Plane) {t : ℝ} (ht : 0 < t)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, feynmanKacKernel V α t x y * g y) ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * Λ * t)) * ∫⁻ x, g x ^ 2 := by
  have hm := hV.continuous.measurable
  obtain ⟨D, hD, hD₀, hcmp⟩ := kernel_le_split_add_error hV hK hV₀ α
  apply kernel_bound_of_small_times hm hK α Λ _ ht hg
  intro δ hδ
  obtain ⟨r, hr, hnear⟩ := Metric.tendsto_nhds_nhds.mp hD δ hδ
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ⟨min r (1 / (K + 1)), lt_min hr (by positivity), ?_⟩
  intro s hs hsr f hf
  have hDδ : D s ≤ δ := by
    have hh := hnear (show dist s 0 < r by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.le]
      exact hsr.trans_le (min_le_left _ _))
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq, sub_zero] using hh.le)
  have hKs : K * s ≤ 1 := by
    have hh := (lt_div_iff₀ (show 0 < K + 1 by linarith)).mp (hsr.trans_le (min_le_right _ _))
    nlinarith only [hh, hs]
  let w (z : Fin n → Plane) := ENNReal.ofReal (1 + s * V z)
  let a := ENNReal.ofReal (1 + s * Λ)
  let b := ENNReal.ofReal (s * D s)
  let S := freeAction α (s / 2) (fun z => w z * freeAction α (s / 2) f z)
  let R (x : Fin n → Plane) := b * freeAction ((2⁻¹ : ℝ) • α) (2 * s) f x
  let M := ENNReal.ofReal (1 + s * K)
  have hw : Measurable w := (measurable_const.add (hm.const_mul s)).ennreal_ofReal
  have hwM (x : Fin n → Plane) : w x ≤ M :=
    ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hK _)) hs.le))
  have hS : Measurable S := measurable_freeAction _ _ (hw.mul (measurable_freeAction _ _ hf))
  have hR : Measurable R := (measurable_freeAction _ _ hf).const_mul b
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hS₂ : ∫⁻ x, S x ^ 2 ≤ a ^ 2 * ∫⁻ y, f y ^ 2 :=
    split_step_sq_le α (by positivity) hw ENNReal.ofReal_ne_top hwM ha
      (fun β _ g hg => weighted_free_half_step_sq hm hK hV₀ hΛ hform β hs hg) hf
  have hR₂ : ∫⁻ x, R x ^ 2 ≤ b ^ 2 * ∫⁻ y, f y ^ 2 := by
    simp_rw [R, mul_pow]
    rw [lintegral_const_mul _ ((measurable_freeAction _ _ hf).pow_const 2)]
    exact mul_le_mul' le_rfl (free_sq_lintegral_le _ (by positivity) hf)
  have hpoint (x : Fin n → Plane) :
      ∫⁻ y, feynmanKacKernel V α s x y * f y ≤ S x + R x := by
    let m (y : Fin n → Plane) := ∫⁻ z, freeDensity α (s / 2) x z *
      (w z * freeDensity α (s / 2) z y)
    have hmx : Measurable (freeDensity α (s / 2) x) :=
      measurable_freeDensity_left α (s / 2) x
    have hmm : Measurable m := by
      let E := Fin n → Plane
      have hq : Measurable (fun p : E × E => freeDensity α (s / 2) p.1 p.2) :=
        measurable_freeDensity α (s / 2)
      have hq' : Measurable (fun p : E × E => freeDensity α (s / 2) p.2 p.1) := by
        simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using hq.comp measurable_swap
      have hh : Measurable (fun p : E × E =>
          freeDensity α (s / 2) x p.2 * (w p.2 * freeDensity α (s / 2) p.2 p.1)) :=
        (hmx.comp measurable_snd).mul ((hw.comp measurable_snd).mul hq')
      exact hh.lintegral_prod_right'
    have hmf : Measurable (fun y => m y * f y) := hmm.mul hf
    have hrf : Measurable (fun y => freeDensity ((2⁻¹ : ℝ) • α) (2 * s) x y * f y) :=
      (measurable_freeDensity_left _ _ x).mul hf
    calc
      _ ≤ ∫⁻ y, (m y + b * freeDensity ((2⁻¹ : ℝ) • α) (2 * s) x y) * f y :=
        lintegral_mono fun y => mul_le_mul' (hcmp s hs hKs x y) le_rfl
      _ = S x + R x := by
        simp_rw [add_mul, mul_assoc]
        rw [lintegral_add_left hmf, lintegral_const_mul _ hrf]
        congr 1
        exact lintegral_split_step α (s / 2) hw hf x
  have hcoef : a + b ≤ ENNReal.ofReal (Real.exp ((Λ + δ) * s)) := by
    dsimp only [a, b]
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hs.le (hD₀ s hs.le))]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hDδ hs.le
    linarith only [hh, Real.add_one_le_exp ((Λ + δ) * s)]
  calc
    _ ≤ ∫⁻ x, (S x + R x) ^ 2 := lintegral_mono fun x => pow_le_pow_left' (hpoint x) 2
    _ ≤ (a + b) ^ 2 * ∫⁻ x, f x ^ 2 := norm_sq_add_le hS hR hS₂ hR₂
    _ ≤ _ := by
      refine mul_le_mul' ((pow_le_pow_left' hcoef 2).trans_eq ?_) le_rfl
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      norm_num
      ring_nf

end KPZ.Foundations.FormBound
