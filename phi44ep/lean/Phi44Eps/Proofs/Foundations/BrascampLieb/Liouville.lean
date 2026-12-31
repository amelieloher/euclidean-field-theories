module

public import Phi44Eps.Proofs.Foundations.BrascampLieb.WeakHarmonic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Square-integrable weakly harmonic functions are constant

If `w` is square integrable for `exp(-V) dx` and `∫ w (L u) exp(-V) dx = 0` for every compactly
supported smooth `u`, with `L = Δ - ∇V · ∇`, then `w` is constant almost everywhere. So the range of
`L` is dense in the functions of mean zero, which is used for the inequality of Brascamp and Lieb
(`paper/phi44eps.tex`, lines 5867, 6507).
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Filter Topology
open scoped ContDiff Gradient

namespace Phi44Eps.Proofs.BrascampLieb

open Phi44Eps.Proofs.Reversible.Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev B (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := stdOrthonormalBasis ℝ E

/-- Cutoffs equal to one on a given compact set, with arbitrarily small slope. -/
private theorem exists_cutoff {K : Set E} (hK : IsCompact K) {t : ℝ} (ht : 0 < t) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ (∀ x, |χ x| ≤ 1) ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ i x, |dd (B E i) χ x| ≤ t := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ 1 f := f.contDiff (n := 1)
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by norm_num))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let a := min (1 / (|R| + 1)) (t / (C + 1))
  have ha : 0 < a := by positivity
  refine ⟨fun x => f (a • x), hf.comp (contDiff_const.smul contDiff_id),
    f.hasCompactSupport.comp_smul ha.ne', fun x => ?_, fun x hx => ?_, fun i x => ?_⟩
  · rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  · apply f.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha.le]
    have h1 : ‖x‖ ≤ |R| + 1 := (hR x hx).trans (by linarith only [le_abs_self R])
    calc a * ‖x‖ ≤ 1 / (|R| + 1) * (|R| + 1) :=
          mul_le_mul (min_le_left _ _) h1 (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  · rw [dd, fderiv_comp_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
    have h1 : |fderiv ℝ f (a • x) (B E i)| ≤ C := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [(B E).norm_eq_one, mul_one]
      exact hC _
    calc a * |fderiv ℝ f (a • x) (B E i)| ≤ t / (C + 1) * C :=
          mul_le_mul (min_le_right _ _) h1 (abs_nonneg _) (by positivity)
      _ ≤ t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith only [ht]

/-- A scale at which `V` and `∇V` oscillate little near a compact set. -/
private theorem exists_scale {V : E → ℝ} (hV : ContDiff ℝ 1 V) {K : Set E} (hK : IsCompact K)
    {t : ℝ} (ht : 0 < t) : ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → V x - V y ≤ 1 ∧
      ∀ i, |dd (B E i) V y - dd (B E i) V x| ≤ t := by
  let G : E → ℝ × E := fun x => (V x, ∇ V x)
  have hG : Continuous G :=
    hV.continuous.prodMk ((toDual ℝ E).symm.toContinuousLinearEquiv.continuous.comp
      (hV.fderiv_right (m := 0) (by norm_num)).continuous)
  have h := hK.uniformContinuousAt_of_continuousAt G (fun x _ => hG.continuousAt)
    (Metric.dist_mem_uniformity (show 0 < min 1 t by positivity))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.mp h
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  have h1 : dist (G x) (G y) < min 1 t := hsub (by rwa [dist_comm]) hx
  have h2 : dist (V x) (V y) < min 1 t := (le_max_left _ _).trans_lt h1
  have h3 : dist (∇ V x) (∇ V y) < min 1 t := (le_max_right _ _).trans_lt h1
  refine ⟨?_, fun i => ?_⟩
  · rw [Real.dist_eq] at h2
    exact (le_abs_self _).trans (h2.le.trans (min_le_left _ _))
  · rw [← inner_gradient_dd, ← inner_gradient_dd, ← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(B E).norm_eq_one, mul_one, ← dist_eq_norm, dist_comm]
    exact h3.le.trans (min_le_right _ _)

variable [MeasurableSpace E] [BorelSpace E] {V w : E → ℝ}

/-- The distributional gradient of a weakly harmonic function vanishes. -/
private theorem integral_mul_dd_eq_zero (hV : ContDiff ℝ 1 V) (hw : LocallyIntegrable w)
    (hw2 : Integrable fun x => w x ^ 2 * Real.exp (-V x))
    (h : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ x, w x * Real.exp (-V x) * generator V u x = 0)
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (i : Fin (Module.finrank ℝ E)) : ∫ x, w x * dd (B E i) η x = 0 := by
  have hVc := hV.continuous
  let ψ : E → ℝ := fun x => w x * Real.exp (-V x / 2)
  let v : E → ℝ := fun x => w x * Real.exp (-V x)
  have hψ : LocallyIntegrable ψ := locallyIntegrable_mul_continuous hw (by fun_prop)
  have hv : LocallyIntegrable v := locallyIntegrable_mul_continuous hw (by fun_prop)
  have hexp (x : E) : Real.exp (-V x / 2) * Real.exp (-V x / 2) = Real.exp (-V x) := by
    rw [← Real.exp_add, add_halves]
  have hψ2 : Integrable fun x => ψ x ^ 2 := by
    refine hw2.congr (Eventually.of_forall fun x => ?_)
    simp only [ψ, mul_pow, pow_two (Real.exp _), hexp]
  have hvψ (y : E) : v y = ψ y * Real.exp (-V y / 2) := by
    simp only [v, ψ, mul_assoc, hexp]
  let W2 := ∫ x, ψ x ^ 2
  have hW2 : 0 ≤ W2 := integral_nonneg fun x => sq_nonneg _
  let Cη := ∫ x, Real.exp (V x) * η x ^ 2
  have hCη : 0 ≤ Cη := integral_nonneg fun x => by positivity
  have hηi : Integrable fun x => Real.exp (V x) * η x ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by have := hη.continuous; fun_prop) ?_
    exact hηc.mono fun x hx h0 => hx (by simp [h0])
  let g : E → ℝ := fun x => Real.exp (V x) * dd (B E i) η x
  have hdη := (contDiff_dd hη (m := 0) (by norm_num) (B E i)).continuous
  have hg : Continuous g := hVc.rexp.mul hdη
  have hgc : HasCompactSupport g := (compact_dd hηc _).mul_left
  have hwg : ∫ x, w x * dd (B E i) η x = ∫ x, v x * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : Real.exp (-V x) * Real.exp (V x) = 1 := by rw [← Real.exp_add]; simp
    simp only [v, g]
    linear_combination (-(w x * dd (B E i) η x)) * h1
  rw [hwg]
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  let s := ε / (2 * (Cη + 1))
  have hs : 0 < s := by positivity
  let n : ℝ := Module.finrank ℝ E
  let t := Real.sqrt (s * ε / (2 * (20 * (n * W2) + 1)))
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = s * ε / (2 * (20 * (n * W2) + 1)) := Real.sq_sqrt (by positivity)
  obtain ⟨χ, hχ, hχc, hχ1, hχK, hχt⟩ := exists_cutoff hηc.isCompact ht
  obtain ⟨δ, hδ, hnear⟩ := exists_scale hV hχc.isCompact ht
  obtain ⟨δ', hδ', hclose⟩ := exists_moll_close hv hg hgc (half_pos hε)
  let d := min δ δ'
  have hd : 0 < d := by positivity
  let φ : ContDiffBump (0 : E) := ⟨d / 2, d, by positivity, by linarith only [hd]⟩
  have h1 := hclose φ (min_le_right _ _)
  obtain ⟨hAi, hA⟩ := integral_energy_regular_le hV hψ hψ2 hv hvψ h φ hχ hχc hχ1 hχt
    (fun x hx y hy => hnear x hx y (hy.trans_le (min_le_left _ _))) i
  let W := regular V v (φ.normed volume)
  have hW : ContDiff ℝ 1 W := contDiff_regular hV hv φ.contDiff_normed φ.hasCompactSupport_normed
  have hdW := (contDiff_dd hW (m := 0) (by norm_num) (B E i)).continuous
  have hA' : ∫ x, Real.exp (-V x) * χ x ^ 2 * dd (B E i) W x ^ 2 ≤ s * ε / 2 := by
    refine hA.trans ?_
    change n * ((16 * t ^ 2 + 4 * t ^ 2) * W2) ≤ s * ε / 2
    have h2 : n * ((16 * t ^ 2 + 4 * t ^ 2) * W2) = t ^ 2 * (20 * (n * W2)) := by ring
    rw [h2, ht2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_pos hs hε]
  have i1 : Integrable fun x => W x * dd (B E i) η x :=
    (hW.continuous.mul hdη).integrable_of_hasCompactSupport (compact_dd hηc _).mul_left
  have i2 : Integrable fun x => dd (B E i) W x * η x :=
    (hdW.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  have hibp : ∫ x, W x * dd (B E i) η x = -∫ x, dd (B E i) W x * η x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1
      ((hW.continuous.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
      (fun x _ => hW.differentiable (by norm_num) x) fun x _ => hη.differentiable (by norm_num) x
  have hWg : ∫ x, moll v (φ.normed volume) x * g x = ∫ x, W x * dd (B E i) η x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [W, g, regular]
    ring
  have hb : |∫ x, dd (B E i) W x * η x| ≤ ε / 2 := by
    have hp (x : E) : |dd (B E i) W x * η x| ≤
        1 / (2 * s) * (Real.exp (-V x) * χ x ^ 2 * dd (B E i) W x ^ 2) +
          s / 2 * (Real.exp (V x) * η x ^ 2) := by
      by_cases hx : η x = 0
      · rw [hx, mul_zero, abs_zero]
        positivity
      · rw [hχK x (subset_tsupport _ hx), one_pow, mul_one]
        have k1 : Real.exp (-V x) = (Real.exp (V x / 2))⁻¹ ^ 2 := by
          rw [← Real.exp_neg, pow_two, ← Real.exp_add]; congr 1; ring
        have k2 : Real.exp (V x) = Real.exp (V x / 2) ^ 2 := by
          rw [pow_two, ← Real.exp_add, add_halves]
        have k3 := Real.exp_pos (V x / 2)
        rw [k1, k2, abs_mul, ← sq_abs (dd (B E i) W x), ← sq_abs (η x)]
        generalize Real.exp (V x / 2) = e at k3 ⊢
        generalize |dd (B E i) W x| = p
        generalize |η x| = q
        have k4 : 1 / (2 * s) * (e⁻¹ ^ 2 * p ^ 2) + s / 2 * (e ^ 2 * q ^ 2) - p * q =
            (e⁻¹ * p - s * (e * q)) ^ 2 / (2 * s) := by
          field_simp
          ring
        have k5 : 0 ≤ (e⁻¹ * p - s * (e * q)) ^ 2 / (2 * s) := by positivity
        linarith only [k4, k5]
    calc |∫ x, dd (B E i) W x * η x| ≤
          ∫ x, (1 / (2 * s) * (Real.exp (-V x) * χ x ^ 2 * dd (B E i) W x ^ 2) +
            s / 2 * (Real.exp (V x) * η x ^ 2)) :=
          abs_integral_le_integral_abs.trans
            (integral_mono i2.abs ((hAi.const_mul _).add (hηi.const_mul _)) hp)
      _ = 1 / (2 * s) * (∫ x, Real.exp (-V x) * χ x ^ 2 * dd (B E i) W x ^ 2) + s / 2 * Cη := by
          rw [integral_add (hAi.const_mul _) (hηi.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 1 / (2 * s) * (s * ε / 2) + s / 2 * Cη := by gcongr
      _ ≤ ε / 2 := by
          have k1 : 1 / (2 * s) * (s * ε / 2) = ε / 4 := by field_simp; norm_num
          have k2 : s / 2 * Cη ≤ ε / 4 := by
            simp only [s]
            rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hε, hCη]
          linarith only [k1, k2]
  rw [hWg, hibp] at h1
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [h3.2, h4.2], by linarith only [h3.1, h4.1]⟩

/-- A function that is square integrable for `exp(-V) dx` and weakly harmonic for
`L = Δ - ∇V · ∇` is constant almost everywhere. -/
theorem ae_const_of_weak_harmonic (hV : ContDiff ℝ 1 V) (hw : LocallyIntegrable w)
    (hw2 : Integrable fun x => w x ^ 2 * Real.exp (-V x))
    (h : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ x, w x * Real.exp (-V x) * generator V u x = 0) :
    ∃ k : ℝ, ∀ᵐ x, w x = k := by
  let φ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hconst (n : ℕ) (x y : E) :
      moll w ((φ n).normed volume) x = moll w ((φ n).normed volume) y := by
    let ρ := (φ n).normed (volume : Measure E)
    have hρ : ContDiff ℝ ∞ ρ := (φ n).contDiff_normed
    have hρ1 : ContDiff ℝ 1 ρ := (φ n).contDiff_normed
    have hc : HasCompactSupport ρ := (φ n).hasCompactSupport_normed
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      ((contDiff_moll hw hρ hc).differentiable (by simp)) (fun x => ?_) x y
    apply ContinuousLinearMap.coe_injective
    refine (B E).toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis]
    change dd (B E i) (moll w ρ) x = 0
    have hu : ContDiff ℝ 1 fun y => ρ (x - y) := hρ1.comp (contDiff_const.sub contDiff_id)
    have h0 := integral_mul_dd_eq_zero hV hw hw2 h hu
      (hc.comp_homeomorph (Homeomorph.subLeft x)) i
    rw [dd_moll hw hρ1 hc, moll, ← neg_eq_zero, ← integral_neg, ← h0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dd_reflect hρ1, mul_neg]
  have hlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2)
    (μ := (volume : Measure E)) hlim (Eventually.of_forall fun n => by
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1) / 2)
      linarith only) hw
  have hae' : ∀ᵐ x, Tendsto (fun n => moll w ((φ n).normed volume) x) atTop (𝓝 (w x)) := by
    filter_upwards [hae] with x hx
    refine hx.congr fun n => ?_
    rw [convolution_eq_swap]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  obtain ⟨x₀, hx₀⟩ := hae'.exists
  refine ⟨w x₀, ?_⟩
  filter_upwards [hae'] with x hx
  exact tendsto_nhds_unique hx (hx₀.congr fun n => hconst n x₀ x)

end Phi44Eps.Proofs.BrascampLieb
