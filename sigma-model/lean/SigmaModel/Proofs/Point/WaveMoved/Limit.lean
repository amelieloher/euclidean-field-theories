module

public import SigmaModel.Proofs.Point.WaveMoved.Estimate
public import SigmaModel.Proofs.Point.WaveMoved.Energy
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The angle quotients converge in operator norm and retain the sharp coefficient (L7429–L7435). -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology Interval

namespace SigmaModel.WaveMoved

open Bg

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Op" => Amb n →L[ℝ] Amb n

private theorem reverseDelta_plane (τ : RotPlane n) (θ : ℝ) :
    reverseDelta (planeIso τ θ) = NormedSpace.exp (θ • (-planeGenerator τ)) - 1 := by
  rw [smul_neg, ← neg_smul]
  ext v : 1
  rfl

private theorem exp_plane_deriv (τ : RotPlane n) :
    HasDerivAt (fun θ : ℝ => NormedSpace.exp (θ • (-planeGenerator τ)))
      (-planeGenerator τ) 0 := by
  simpa using hasDerivAt_exp_smul_const' (-planeGenerator τ) (0 : ℝ)

/-- The normalized change of the rotated spin has the inverse plane generator as its limit. -/
def angleSlope (τ : RotPlane n) (θ : ℝ) : Op :=
  θ⁻¹ • reverseDelta (planeIso τ θ)

theorem angleSlope_tendsto (τ : RotPlane n) :
    Tendsto (angleSlope τ) (𝓝[≠] (0 : ℝ)) (𝓝 (-planeGenerator τ)) := by
  have h := (exp_plane_deriv τ).tendsto_slope_zero
  change Tendsto (fun θ => θ⁻¹ • reverseDelta (planeIso τ θ)) _ _
  simp_rw [reverseDelta_plane]
  simpa using h

theorem turnCost_tendsto (β : ℝ) (τ : RotPlane n) :
    Tendsto (fun θ => Real.exp (turnCost β (planeIso τ θ))) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have h : Tendsto (fun θ : ℝ => NormedSpace.exp (θ • (-planeGenerator τ)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : Op)) := by
    simpa using (exp_plane_deriv τ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h' := (h.sub (tendsto_const_nhds (x := (1 : Op)))).norm.const_mul (4 * β)
  have h'' := Real.continuous_exp.continuousAt.tendsto.comp h'
  change Tendsto (fun θ => Real.exp (4 * β * ‖reverseDelta (planeIso τ θ)‖)) _ _
  simp_rw [reverseDelta_plane]
  change Tendsto (fun θ => Real.exp (4 * β *
      ‖NormedSpace.exp (θ • (-planeGenerator τ)) - 1‖)) _
      (𝓝 (Real.exp (4 * β * ‖(1 : Op) - 1‖))) at h''
  simpa only [sub_self, norm_zero, mul_zero, Real.exp_zero] using h''

/-- Energy of one drift block against a continuous time-dependent form. -/
@[expose] def sourceTimeEnergy (I : Finset (Site t w)) (y : Site t w) (u : ℝ)
    (v : ℝ → FormL2 μ) (A : Op) : ℝ :=
  ∫ s in Set.uIoc 0 u, ‖sourceMap I y A (v s)‖ ^ 2

theorem sourceTimeEnergy_smul (I : Finset (Site t w)) (y : Site t w) (u : ℝ)
    (v : ℝ → FormL2 μ) (A : Op) (c : ℝ) :
    sourceTimeEnergy I y u v (c • A) = c ^ 2 * sourceTimeEnergy I y u v A := by
  unfold sourceTimeEnergy
  simp only [sourceMap_smul, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, integral_const_mul]

theorem sourceTimeEnergy_continuous (I : Finset (Site t w)) (y : Site t w) (u : ℝ)
    (v : ℝ → FormL2 μ) (hv : Continuous v) :
    Continuous (sourceTimeEnergy I y u v) := by
  apply continuous_iff_continuousAt.mpr
  intro A₀
  unfold sourceTimeEnergy
  apply continuousAt_of_dominated (bound := fun s => (4 * (‖A₀‖ + 1) * ‖v s‖) ^ 2)
  · exact .of_forall fun A =>
      (((sourceMap I y A).continuous.comp hv).norm.pow 2).aestronglyMeasurable
  · have h : ∀ᶠ A : Op in 𝓝 A₀, ‖A‖ < ‖A₀‖ + 1 :=
      continuous_norm.continuousAt.eventually_lt (continuousAt_const) (by linarith)
    filter_upwards [h] with A hA
    apply Eventually.of_forall
    intro s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) ((sourceMap_norm I y A (v s)).trans ?_) _
    gcongr
  · exact ((continuous_const.mul hv.norm).pow 2).integrableOn_uIoc
  · exact .of_forall fun s => by
      have h : Continuous (fun A : Op => sourceMap I y A (v s)) := by
        simp only [← sourceLinear_apply]
        exact (sourceLinear I y).continuous.clm_apply continuous_const
      exact (h.norm.pow 2).continuousAt

/-- Sharp limiting energy coefficient for a fixed rotation plane. -/
theorem angle_majorant_tendsto (β : ℝ) (I : Finset (Site t w)) (y : Site t w)
    (τ : RotPlane n) (u : ℝ) (v : ℝ → FormL2 μ) (hv : Continuous v) :
    Tendsto (fun θ => Real.exp (turnCost β (planeIso τ θ)) * β * |u| *
      sourceTimeEnergy I y u v (angleSlope τ θ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (β * |u| * sourceTimeEnergy I y u v (planeGenerator τ))) := by
  have h := (sourceTimeEnergy_continuous I y u v hv).continuousAt.tendsto.comp
    (angleSlope_tendsto τ)
  have h' := (((turnCost_tendsto β τ).mul (tendsto_const_nhds (x := β))).mul
    (tendsto_const_nhds (x := |u|))).mul h
  have he : sourceTimeEnergy I y u v (-planeGenerator τ) =
      sourceTimeEnergy I y u v (planeGenerator τ) := by
    have h₀ := sourceTimeEnergy_smul I y u v (planeGenerator τ) (-1)
    have he' : (-1 : ℝ) • planeGenerator τ = -planeGenerator τ := by
      ext v : 1
      simp [smul_apply, neg_apply]
    rw [he'] at h₀
    norm_num at h₀
    exact h₀
  simpa only [Function.comp_apply, one_mul, he] using h'

theorem angleSlope_scale (τ : RotPlane n) {θ : ℝ} (hθ : θ ≠ 0) :
    reverseDelta (planeIso τ θ) = θ • angleSlope τ θ := by
  rw [angleSlope, smul_smul, mul_inv_cancel₀ hθ, one_smul]

/-- Sum of the limiting coefficients after integrating the boundary estimate in time. -/
theorem time_energy_sum (β : ℝ) (hβ : 0 ≤ β) (I N : Finset (Site t w))
    (hN : ∀ y ∈ N, y ∉ I) (u : ℝ) (v : ℝ → FormL2 μ) (hv : Continuous v) :
    ∑ y ∈ N, ∑ τ : RotPlane n,
      ENNReal.ofReal (β * |u| * sourceTimeEnergy I y u v (planeGenerator τ)) ≤
      ENNReal.ofReal (16 * β * |u|) *
        ∫⁻ s in Set.uIoc 0 u, rangeWeightedNorm (rangeInner I) (v s) ^ 2 := by
  let b (y : Site t w) (τ : RotPlane n) (s : ℝ) :=
    ‖sourceMap I y (planeGenerator τ) (v s)‖ ^ 2
  have hb (y : Site t w) (τ : RotPlane n) : Continuous (b y τ) :=
    ((sourceMap I y (planeGenerator τ)).continuous.comp hv).norm.pow 2
  have hbn (y : Site t w) (τ : RotPlane n) (s : ℝ) : 0 ≤ b y τ s := sq_nonneg _
  have he (y : Site t w) (τ : RotPlane n) :
      ENNReal.ofReal (β * |u| * sourceTimeEnergy I y u v (planeGenerator τ)) =
        ENNReal.ofReal (β * |u|) *
          ∫⁻ s in Set.uIoc 0 u, ENNReal.ofReal (b y τ s) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hβ (abs_nonneg u))]
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal (hb y τ).integrableOn_uIoc
      (.of_forall (hbn y τ))
  simp_rw [he, ← Finset.mul_sum, ← lintegral_finsetSum _
    (fun τ _ => (hb _ τ).measurable.ennreal_ofReal)]
  rw [← lintegral_finsetSum _ (fun y _ =>
    Finset.measurable_fun_sum _ fun τ _ => (hb y τ).measurable.ennreal_ofReal)]
  calc
    _ ≤ ENNReal.ofReal (β * |u|) *
      ∫⁻ s in Set.uIoc 0 u, 16 * rangeWeightedNorm (rangeInner I) (v s) ^ 2 := by
        gcongr
        exact sources_energy I N hN _
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc,
        ← ENNReal.ofReal_ofNat (n := 16), ← ENNReal.ofReal_mul (mul_nonneg hβ (abs_nonneg u))]
      congr 2
      ring

end

end SigmaModel.WaveMoved
