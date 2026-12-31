module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.RemovalRatio.Periodized
import KPZ.Proofs.Sec08.RemovalRatio.Profile
import Mathlib.MeasureTheory.Integral.MeanInequalities
public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.RemovalRatio.Kernels

/-!
# Kernel integrals for Lemma 8.5

Copy of `lean/KPZ/Proofs/Sec08/RemovalRatio/Kernels.lean` (original paper)
for tori of side `1 ≤ l` in place of `8 ≤ l`, in the namespace `KPZ.Removal.SmallTorus` under the
same names, for paper 1, Lemma A.5 (`l.removal`). The
hypothesis on `l` enters only through `KPZ.Weak.TwoPaths.Stmt` (paper 1, Lemma A.4 for `1 ≤ l`,
`0 < t ≤ 1`), applied at times `r ≤ 1` (original paper: `r ≤ 4`, with `Moments.partKernel.Stmt`).

The single-kernel logarithmic test of Step 2 of the proof of Lemma 8.5 and the
two-kernel bound of Step 4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Removal.SmallTorus

private theorem lintegral_mul_le_of_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : (∫⁻ x, f x ^ 2 ∂μ) ≤ ENNReal.ofReal (a ^ 2))
    (hgb : (∫⁻ x, g x ^ 2 ∂μ) ≤ ENNReal.ofReal (b ^ 2)) :
    (∫⁻ x, f x * g x ∂μ) ≤ ENNReal.ofReal (a * b) := by
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (by constructor <;> norm_num : Real.HolderConjugate 2 2) hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat] at hc
  refine hc.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hfa (by norm_num))
    (ENNReal.rpow_le_rpow hgb (by norm_num))).trans_eq ?_)
  rw [ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hb, ← ENNReal.rpow_ofNat,
    ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num [ENNReal.ofReal_mul ha]

/-- Joint measurability in the drift and both endpoints at a fixed time. -/
private theorem measurable_kernel_section (η : Mollifier) {d v r : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (α z : Plane) :
    Measurable (relativeKernel η d v l α r z) := by
  let e (u : Plane) : Plane × Plane × Plane := (α, z, u)
  have he : Measurable e := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h := (ratio_measurable_relativeKernel (v := v) (r := r) η hd hl).comp he
  simpa only [Function.comp_def, e] using h

private theorem measurable_logProfile {d r : ℝ} {l : ℝ≥0∞} :
    Measurable (logProfile d l r) := by
  unfold logProfile torusNorm
  have hi := (Metric.continuous_infDist_pt (lattice l)).measurable
  exact measurable_const.add (measurable_const.max
    (Real.measurable_log.comp (measurable_const.div (measurable_const.add hi))))

/-- The uniform estimate of Step 2 of the proof of Lemma 8.5. -/
public theorem ratio_kernel_log_moment (hK : KPZ.Weak.TwoPaths.Stmt)
    (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (m : ℝ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      1 ≤ l → ENNReal.ofReal d ≤ l → ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ α z : Plane,
      (∫⁻ u, relativeKernel η d v l α r z u *
        ENNReal.ofReal (logProfile d l (2 * r) u ^ (2 * m))) ≤
        ENNReal.ofReal (C * logProfile d l r z) := by
  unfold KPZ.Weak.TwoPaths.Stmt at hK
  obtain ⟨C, hC, hkernel⟩ := hK η C₀ hC₀
  obtain ⟨B, hB, hprofile⟩ := ratio_logProfile_excess_l2 m hm
  refine ⟨C + C * Real.sqrt B, by positivity, ?_⟩
  intro d v hw l hl hdl r hr hr4 α z
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  let k := relativeKernel η d v l α r z
  let f (u : Plane) := ∑' β : lattice l, k (u + β)
  let g (u : Plane) := ENNReal.ofReal (logProfile d l (2 * r) u ^ (2 * m) - 1)
  have hk : Measurable k := measurable_kernel_section (v := v) (r := r) η hw.d_pos hl0 α z
  have hcount : Countable (lattice l) := by
    unfold lattice
    exact Set.countable_range _
  let _ := hcount
  have hf : Measurable f := Measurable.tsum fun β =>
    hk.comp (measurable_id.add measurable_const)
  have hg : Measurable g := by
    have hlog : Measurable (logProfile d l (2 * r)) := measurable_logProfile
    exact ENNReal.measurable_ofReal.comp
      ((hlog.pow_const (2 * m)).sub_const 1)
  have hper (u : Plane) (β : lattice l) : g (u + β) = g u := by
    simp only [g, logProfile, ratio_torusNorm_add_period]
  have hlog (s : ℝ) (u : Plane) : 1 ≤ logProfile d l s u :=
    le_add_of_nonneg_right (le_max_left _ _)
  have hgp (u : Plane) : 0 ≤ logProfile d l (2 * r) u ^ (2 * m) - 1 :=
    sub_nonneg.2 (Real.one_le_rpow (hlog _ _) (by linarith))
  have hsplit (u : Plane) : ENNReal.ofReal (logProfile d l (2 * r) u ^ (2 * m)) = 1 + g u := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hgp u), add_sub_cancel]
  let a := C * (Real.sqrt r)⁻¹ * logProfile d l r z
  let b := Real.sqrt (B * r)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (zero_le_one.trans (hlog _ _))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hgB : (∫⁻ u in cell l, g u ^ 2) ≤ ENNReal.ofReal (b ^ 2) := by
    simp_rw [g, ← ENNReal.ofReal_pow (hgp _) 2]
    rw [Real.sq_sqrt (by positivity : 0 ≤ B * r)]
    exact hprofile hw.d_pos hr hl0
  have he := lintegral_mul_le_of_sq (volume.restrict (cell l)) hf hg ha hb
    (hkernel d v hw l hl hdl r hr hr4 α z).1 hgB
  have hab : a * b = (C * Real.sqrt B) * logProfile d l r z := by
    dsimp [a, b]
    rw [Real.sqrt_mul hB.le]
    field_simp [Real.sqrt_ne_zero'.2 hr]
  simp_rw [hsplit, mul_add, mul_one]
  rw [lintegral_add_left hk, ← ratio_lintegral_periodized_mul hl0 hk hg hper]
  refine (add_le_add (hkernel d v hw l hl hdl r hr hr4 α z).2 he).trans_eq ?_
  rw [hab, ← ENNReal.ofReal_add (mul_nonneg hC.le (zero_le_one.trans (hlog _ _)))
    (mul_nonneg (by positivity) (zero_le_one.trans (hlog _ _))), add_mul]

/-- The product integral of Step 4 of the proof of Lemma 8.5. The factor (r) cancels the two
factors (r^{-1/2}) in the (L^2) bounds. -/
public theorem ratio_kernel_product (hK : KPZ.Weak.TwoPaths.Stmt)
    (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      1 ≤ l → ENNReal.ofReal d ≤ l → ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ α α' z z' : Plane,
      ENNReal.ofReal r * (∫⁻ u, relativeKernel η d v l α r z u *
        relativeKernel η d v l α' r z' u) ≤
        ENNReal.ofReal (C * logProfile d l r z * logProfile d l r z') := by
  unfold KPZ.Weak.TwoPaths.Stmt at hK
  obtain ⟨C, hC, hkernel⟩ := hK η C₀ hC₀
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro d v hw l hl hdl r hr hr4 α α' z z'
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hk (α z : Plane) : Measurable (relativeKernel η d v l α r z) :=
    measurable_kernel_section (v := v) (r := r) η hw.d_pos hl0 α z
  let a (z : Plane) := C * (Real.sqrt r)⁻¹ * logProfile d l r z
  have ha (z : Plane) : 0 ≤ a z :=
    mul_nonneg (by positivity)
      (zero_le_one.trans (le_add_of_nonneg_right (le_max_left _ _)))
  have hs (α z : Plane) :
      (∫⁻ u, relativeKernel η d v l α r z u ^ 2) ≤ ENNReal.ofReal (a z ^ 2) :=
    (ratio_lintegral_sq_le_periodized hl0 (hk α z)).trans (hkernel d v hw l hl hdl r hr hr4 α z).1
  refine (mul_le_mul_right (lintegral_mul_le_of_sq volume
    (hk α z) (hk α' z') (ha z) (ha z') (hs α z) (hs α' z')) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hr.le]
  congr 1
  dsimp [a]
  nth_rw 1 [← Real.sq_sqrt hr.le]
  field_simp [Real.sqrt_ne_zero'.2 hr]

end KPZ.Removal.SmallTorus
