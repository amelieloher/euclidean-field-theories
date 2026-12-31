module

public import SigmaModel.Proofs.Spin.Contraction.OutputCurve
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout

/-!
# Full-window output chart and its fixed-pole derivative
L3472 and L3496. The output test uses the same noise scale as the
input test. This generalizes the fixed-pole curve argument of
`SigmaModel/Proofs/Spin/Contraction/OutputCurve.lean` to a full window.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction Filter
open scoped Topology RealInnerProductSpace

/-- A full output spin field is recovered by reading its scaled tangent projections. -/
theorem full_chart_readout {X : Type} {n : ℕ} (e : Sph n) (V : Config X n)
    {g σ : ℝ} (hσ : 0 < σ) (hg₀ : g ≠ 0) (hg : |g| * (2 * σ ^ 20) < 1)
    (hV : ∀ y, 0 ≤ inner ℝ (e : Amb n) (V y : Amb n))
    (hw : ∀ y, ‖g⁻¹ • spinProj e (V y : Amb n)‖ ≤ σ ^ 20) :
    let w : X × Fin n → ℝ := fun j => (g⁻¹ • spinProj e (V j.1 : Amb n) : Amb n) j.2
    spinChartReadAmbient e g σ w = V := by
  intro w
  funext y
  exact chart_readout_recovers e V y hσ hg₀ hg (hV y) (hw y)

/-- An affine variation of the full-window coordinates has the prescribed
tangent velocity in the ambient spin fields. -/
theorem full_chart_tangent_curve {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) (V : Config X n) (u : X → Amb n)
    (ht : ∀ y, inner ℝ (V y : Amb n) (u y) = 0)
    {g σ : ℝ} (hσ : 0 < σ) (hg₀ : g ≠ 0) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2)
    (hV : ∀ y, 0 < inner ℝ (e : Amb n) (V y : Amb n))
    (hw : ∀ y, ‖g⁻¹ • spinProj e (V y : Amb n)‖ < σ ^ 20) :
    let w : X × Fin n → ℝ := fun j => (g⁻¹ • spinProj e (V j.1 : Amb n) : Amb n) j.2
    let h : X × Fin n → ℝ := fun j => (g⁻¹ • spinProj e (u j.1) : Amb n) j.2
    HasDerivAt (fun t : ℝ => ambientConfig (spinChartReadAmbient e g σ (w + t • h))) u 0 := by
  intro w h
  apply hasDerivAt_pi.mpr
  intro y
  let a := spinProj (e : Amb n) (V y : Amb n)
  let k := spinProj (e : Amb n) (u y)
  let w' := g⁻¹ • a
  let h' := g⁻¹ • k
  have he : g • w' = a := by
    rw [show w' = g⁻¹ • a from rfl, smul_smul, mul_inv_cancel₀ hg₀, one_smul]
  have hk : g • h' = k := by
    rw [show h' = g⁻¹ • k from rfl, smul_smul, mul_inv_cancel₀ hg₀, one_smul]
  have hsmall : ‖a‖ ≤ 1 / 2 := by
    rw [← he, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((hw y).le.trans
      (by nlinarith only [pow_nonneg hσ.le 20])) (abs_nonneg _)).trans hg
  have Hd := graph_tangent_curve e (V y) (u y) (hV y) (ht y) hsmall
  have hloc : ∀ᶠ t : ℝ in 𝓝 0, ‖w' + t • h'‖ < σ ^ 20 := by
    have hc : Continuous (fun t : ℝ => ‖w' + t • h'‖) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hw y)
  refine Hd.congr_of_eventuallyEq ?_
  filter_upwards [hloc] with t ht₁
  change (spinChartPoint e g σ (spinChartProject e (w + t • h) y) : Amb n) = _
  rw [chartPoint_eq_clipped_graph e hσ (hg.trans_lt (by norm_num))]
  let z := spinChartProject e (w + t • h) y
  have htan (v : Amb n) : inner ℝ (e : Amb n) (spinProj (e : Amb n) v) = 0 := by
    have he : ‖(e : Amb n)‖ = 1 := by simp
    simp [spinProj, inner_sub_right, real_inner_smul_right, he]
  have hz : (z : Amb n) = w' + t • h' := by
    change spinProj (e : Amb n) (w' + t • h') = _
    have hw' : inner ℝ (e : Amb n) w' = 0 := by
      change inner ℝ (e : Amb n) (g⁻¹ • a) = 0
      rw [real_inner_smul_right, htan, mul_zero]
    have hh' : inner ℝ (e : Amb n) h' = 0 := by
      dsimp only [h']
      rw [real_inner_smul_right, htan, mul_zero]
    simp [spinProj, inner_add_right, real_inner_smul_right, hw', hh']
  have hclip : spinChartClip σ z = z := by
    apply radialClip_eq_self (pow_pos hσ 20)
    change ‖(z : Amb n)‖ ≤ _
    rw [hz]
    exact ht₁.le
  change spinGraphChart e (g • spinChartClip σ z) = _
  rw [hclip, spinGraphChart]
  have H : (g • z : SpinTangent e).val = a + t • k := by
    change g • (z : Amb n) = _
    rw [hz, smul_add, smul_comm g t, he, hk]
  change √(1 - ‖(g • z : SpinTangent e).val‖ ^ 2) • (e : Amb n) +
    (g • z : SpinTangent e).val = _
  rw [H]
  abel

end SigmaModel.SpinSource
