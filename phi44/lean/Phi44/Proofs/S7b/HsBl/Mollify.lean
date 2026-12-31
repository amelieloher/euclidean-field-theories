module

public import Phi44.Proofs.S7b.HsBl.Generator
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Mollification by smooth bumps

The regularization `∫ g(y) ρ(x - y) dy` and the estimates used in the Liouville theorem for the
generator `Δ - ∇V · ∇`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Filter Topology Metric
open scoped ContDiff

namespace Phi44.Proofs.HsBl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The regularization of `g` by the kernel `ρ`. -/
@[expose] def moll (g ρ : E → ℝ) (x : E) : ℝ := ∫ y, g y * ρ (x - y)

private theorem moll_eq (g ρ : E → ℝ) :
    moll g ρ = convolution g ρ (ContinuousLinearMap.mul ℝ ℝ) volume := rfl

theorem integrable_moll_integrand {g ρ : E → ℝ} (hg : LocallyIntegrable g) (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (x : E) : Integrable fun y => g y * ρ (x - y) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg hρ x

/-- Convolution of a locally integrable function with a continuous compactly supported kernel. -/
@[expose] def moll_src {g ρ : E → ℝ} (_hg : LocallyIntegrable g) (_hρ : Continuous ρ)
    (_hc : HasCompactSupport ρ) (x : E) : ℝ :=
  moll g ρ x

theorem contDiff_moll {g ρ : E → ℝ} (hg : LocallyIntegrable g) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) : ContDiff ℝ ∞ (moll g ρ) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hg hρ

theorem dd_moll {g ρ : E → ℝ} (hg : LocallyIntegrable g) (hρ : ContDiff ℝ 1 ρ)
    (hc : HasCompactSupport ρ) (v : E) : dd v (moll g ρ) = moll g (dd v ρ) := by
  funext x
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hg hρ x
  rw [dd, moll_eq, h.fderiv, convolution_precompR_apply _ hg (hc.fderiv ℝ)
    (hρ.continuous_fderiv (by norm_num))]
  rfl

/-- Monotonicity of the regularization, with the comparison needed only near the point. -/
theorem abs_moll_le {a b : E → ℝ} (ha : LocallyIntegrable a) (hb : LocallyIntegrable b)
    (φ : ContDiffBump (0 : E)) (x : E) (h : ∀ y, dist y x < φ.rOut → |a y| ≤ b y) :
    |moll a (φ.normed volume) x| ≤ moll b (φ.normed volume) x := by
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (integrable_moll_integrand ha φ.continuous_normed φ.hasCompactSupport_normed x).abs
    (integrable_moll_integrand hb φ.continuous_normed φ.hasCompactSupport_normed x) fun y => ?_)
  simp only [abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
  by_cases hy : dist y x < φ.rOut
  · exact mul_le_mul_of_nonneg_right (h y hy) (φ.nonneg_normed _)
  · have h0 : φ.normed volume (x - y) = 0 := by
      rw [← Function.notMem_support, φ.support_normed_eq, mem_ball, dist_zero_right,
        ← dist_eq_norm, dist_comm]
      exact hy
    rw [h0, mul_zero, mul_zero]

theorem moll_const_mul (a : ℝ) (g ρ : E → ℝ) (x : E) :
    moll (fun y => a * g y) ρ x = a * moll g ρ x := by
  rw [moll, moll, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)

/-- The regularization contracts `L²`. -/
theorem integral_moll_sq_le {ψ : E → ℝ} (hψ : LocallyIntegrable ψ)
    (h2 : Integrable fun x => ψ x ^ 2) (φ : ContDiffBump (0 : E)) :
    Integrable (fun x => moll ψ (φ.normed volume) x ^ 2) ∧
      ∫ x, moll ψ (φ.normed volume) x ^ 2 ≤ ∫ x, ψ x ^ 2 := by
  let ρ := φ.normed (volume : Measure E)
  have hc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ : Continuous ρ := φ.continuous_normed
  have i2 : Integrable (moll (fun y => ψ y ^ 2) ρ) :=
    h2.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) φ.integrable_normed
  have hle (x : E) : moll ψ ρ x ^ 2 ≤ moll (fun y => ψ y ^ 2) ρ x := by
    let m := moll ψ ρ x
    have j1 := integrable_moll_integrand hψ hρ hc x
    have j2 := integrable_moll_integrand h2.locallyIntegrable hρ hc x
    have j0 : Integrable fun y => ρ (x - y) := φ.integrable_normed.comp_sub_left x
    have h1 : ∫ y, ρ (x - y) = 1 :=
      (integral_sub_left_eq_self ρ volume x).trans φ.integral_normed
    have h : 0 ≤ ∫ y, (ψ y - m) ^ 2 * ρ (x - y) :=
      integral_nonneg fun y => mul_nonneg (sq_nonneg _) (φ.nonneg_normed _)
    have e (y : E) : (ψ y - m) ^ 2 * ρ (x - y) =
        ψ y ^ 2 * ρ (x - y) - 2 * m * (ψ y * ρ (x - y)) + m ^ 2 * ρ (x - y) := by ring
    have j3 : Integrable fun y => ψ y ^ 2 * ρ (x - y) - 2 * m * (ψ y * ρ (x - y)) :=
      j2.sub (j1.const_mul _)
    rw [integral_congr_ae (Eventually.of_forall e), integral_add j3
      (j0.const_mul _), integral_sub j2 (j1.const_mul _), integral_const_mul, integral_const_mul,
      h1] at h
    change 0 ≤ moll (fun y => ψ y ^ 2) ρ x - 2 * m * m + m ^ 2 * 1 at h
    change m ^ 2 ≤ _
    linarith only [h]
  have i1 : Integrable fun x => moll ψ ρ x ^ 2 := by
    refine i2.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((contDiff_moll hψ φ.contDiff_normed hc).continuous.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x
  refine ⟨i1, (integral_mono i1 i2 hle).trans_eq ?_⟩
  have h := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure E))
    (ν := volume) h2 φ.integrable_normed
  change ∫ x, moll (fun y => ψ y ^ 2) ρ x = _ at h
  rw [h, φ.integral_normed]
  exact mul_one _

/-- The regularization is symmetric for an even kernel. -/
private theorem integral_moll_mul {v g ρ : E → ℝ} (hv : LocallyIntegrable v) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (he : ∀ x, ρ (-x) = ρ x) : ∫ x, moll v ρ x * g x = ∫ y, v y * moll g ρ y := by
  let S : Set E := (fun p : E × E => p.1 - p.2) '' (tsupport g ×ˢ tsupport ρ)
  have hS : IsCompact S := (hgc.isCompact.prod hc.isCompact).image (by fun_prop)
  let v' := S.indicator v
  have hv' : Integrable v' :=
    (integrable_indicator_iff hS.measurableSet).mpr (hv.integrableOn_isCompact hS)
  have e (x y : E) : v y * ρ (x - y) * g x = g x * v' y * ρ (x - y) := by
    by_cases hy : y ∈ S
    · rw [show v' y = v y from Set.indicator_of_mem hy v]
      ring
    · rw [show v' y = 0 from Set.indicator_of_notMem hy v]
      by_cases hx : x ∈ tsupport g
      · have h0 : ρ (x - y) = 0 := by
          by_contra hn
          exact hy ⟨(x, x - y), ⟨hx, subset_tsupport _ hn⟩, sub_sub_cancel x y⟩
        rw [h0]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hx]
        ring
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hρ
  have hi : Integrable (Function.uncurry fun x y => g x * v' y * ρ (x - y))
      ((volume : Measure E).prod volume) := by
    refine ((hg.integrable_of_hasCompactSupport hgc).mul_prod hv').mul_bdd (c := C) ?_ ?_
    · exact (hρ.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => hC _
  calc ∫ x, moll v ρ x * g x = ∫ x, ∫ y, g x * v' y * ρ (x - y) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [moll]
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => e x y)
    _ = ∫ y, ∫ x, g x * v' y * ρ (x - y) := integral_integral_swap hi
    _ = ∫ y, v y * moll g ρ y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [moll]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [← e, ← he (x - y), neg_sub]
        ring

private theorem abs_moll_sub_le {g : E → ℝ} (hg : Continuous g) (φ : ContDiffBump (0 : E)) (x : E) {r : ℝ}
    (h : ∀ y, dist y x < φ.rOut → dist (g y) (g x) ≤ r) :
    |moll g (φ.normed volume) x - g x| ≤ r := by
  have h1 := φ.dist_normed_convolution_le (μ := (volume : Measure E)) (g := g) (x₀ := x)
    hg.aestronglyMeasurable fun y hy => h y hy
  rw [convolution_eq_swap] at h1
  rw [← Real.dist_eq]
  refine le_of_eq_of_le ?_ h1
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- Regularizations of a locally integrable function converge weakly as the radius shrinks. -/
theorem exists_moll_close {v g : E → ℝ} (hv : LocallyIntegrable v) (hg : Continuous g)
    (hgc : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : E), φ.rOut ≤ δ →
      |(∫ x, moll v (φ.normed volume) x * g x) - ∫ x, v x * g x| ≤ ε := by
  let K := cthickening 1 (tsupport g)
  have hK : IsCompact K := hgc.isCompact.cthickening
  let J := ∫ x in K, |v x|
  have hJ : 0 ≤ J := integral_nonneg fun x => abs_nonneg _
  have hKi : IntegrableOn (fun x => |v x|) K := (hv.integrableOn_isCompact hK).abs
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) (ε / (J + 1)) (by positivity)
  refine ⟨min δ 1, by positivity, fun φ hφ => ?_⟩
  have hb (x : E) : |moll g (φ.normed volume) x - g x| ≤ K.indicator (fun _ => ε / (J + 1)) x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact abs_moll_sub_le hg φ x fun y hy => (hu (hy.trans_le (hφ.trans (min_le_left _ _)))).le
    · rw [Set.indicator_of_notMem hx]
      have h0 (y : E) (hy : dist y x < 1) : g y = 0 := by
        by_contra hn
        refine hx (thickening_subset_cthickening _ _ ?_)
        exact mem_thickening_iff.mpr ⟨y, subset_tsupport _ hn, by rwa [dist_comm]⟩
      refine abs_moll_sub_le hg φ x fun y hy => ?_
      rw [h0 y (hy.trans_le (hφ.trans (min_le_right _ _))), h0 x (by simp), dist_self]
  have hm : Continuous (moll g (φ.normed volume)) :=
    (contDiff_moll hg.locallyIntegrable φ.contDiff_normed φ.hasCompactSupport_normed).continuous
  have hmc : HasCompactSupport (moll g (φ.normed volume)) :=
    hgc.convolution (ContinuousLinearMap.mul ℝ ℝ) φ.hasCompactSupport_normed
  have i1 : Integrable fun x => v x * moll g (φ.normed volume) x :=
    hv.integrable_smul_right_of_hasCompactSupport hm hmc
  have i2 : Integrable fun x => v x * g x := hv.integrable_smul_right_of_hasCompactSupport hg hgc
  have hsw := integral_moll_mul (ρ := φ.normed volume) hv hg hgc φ.continuous_normed
    φ.hasCompactSupport_normed φ.normed_neg
  rw [hsw, ← integral_sub i1 i2]
  calc |∫ x, v x * moll g (φ.normed volume) x - v x * g x|
      ≤ ∫ x, K.indicator (fun x => |v x| * (ε / (J + 1))) x := by
        refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs
          ((integrable_indicator_iff hK.measurableSet).mpr (hKi.mul_const _)) fun x => ?_)
        simp only
        rw [← mul_sub, abs_mul]
        refine (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans_eq ?_
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    _ = J * (ε / (J + 1)) := by
        rw [integral_indicator hK.measurableSet, integral_mul_const]
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith only [hε]

end Phi44.Proofs.HsBl
